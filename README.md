# sml-bigint

[![CI](https://github.com/sjqtentacles/sml-bigint/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-bigint/actions/workflows/ci.yml)

Arbitrary-precision signed integers for Standard ML: pure, deterministic, and
dependency-free.

`sml-bigint` is the number-theory workhorse of the collection -- the piece you
reach for when machine `int` runs out of bits: factorials, combinatorics, RSA-
style modular exponentiation, GCDs, and probabilistic primality testing.
Everything is pure Standard ML over the Basis library, with no FFI, threads,
clock, or RNG, so a given input always produces the same output.

The arithmetic core is verified against the Basis `IntInf` structure on a
seeded pseudo-random stream of inputs, on **MLton** and **Poly/ML**; the suite
produces identical results across both compilers.

## How it works

| Concern | Approach |
| --- | --- |
| Representation | sign-magnitude over little-endian base-2^32 `Word32` limbs |
| Intermediate products | `Word64` (so `a*b + c + d` never overflows for 32-bit terms) |
| Multiplication | Karatsuba above a limb cutoff, schoolbook below |
| Division | Knuth's Algorithm D (TAOCP 4.3.1), one `Word64` divide per quotient limb (floored `divMod`, truncated `quotRem`) |
| GCD | binary (Stein) algorithm |
| Modular exponentiation | Montgomery multiplication with a 4-bit window for odd moduli; square-and-multiply with a division per step for even ones |
| Radix conversion | digits peeled and parsed a limb-sized chunk at a time (9 decimal digits per pass) |
| Primality | Miller-Rabin over the fixed bases 2..37 (proven below 3.18e23), plus a strong Lucas test above that |

String output follows the Basis convention of a leading `~` for negatives, so
`toString` agrees character-for-character with `IntInf.toString`.

## API

```sml
structure BigInt : sig
  eqtype int                                    (* = is numeric equality *)

  val fromInt    : Int.int -> int
  val toInt      : int -> Int.int option       (* NONE when out of Int range *)
  val fromString : string -> int option        (* base 10, optional ~ / - / + *)
  val toString   : int -> string                (* base 10, ~-prefixed *)
  val toStringRadix : int -> int -> string      (* radix (2..36) -> n -> string *)

  val ~   : int -> int
  val +   : int * int -> int
  val -   : int * int -> int
  val *   : int * int -> int
  val add : int * int -> int                    (* prefix spellings *)
  val sub : int * int -> int
  val mul : int * int -> int

  val divMod  : int * int -> int * int          (* floored;   like IntInf.divMod  *)
  val quotRem : int * int -> int * int          (* truncated; like IntInf.quotRem *)
  val compare : int * int -> order
  val sign : int -> int
  val abs  : int -> int

  val pow    : int * int -> int                 (* Domain on negative exponent *)
  val gcd    : int * int -> int                 (* always non-negative *)
  val modpow : int * int * int -> int           (* (b^e) mod m, e >= 0, m > 0 *)
  val isProbablePrime : int * int -> bool        (* (n, rounds): Miller-Rabin *)

  (* roots, bitwise ops and byte serialization -- see below *)
  val isqrt : int -> int
  val sqrt  : int -> int
  val nthRoot : Int.int * int -> int
  val andb : int * int -> int   val orb  : int * int -> int
  val xorb : int * int -> int   val notb : int -> int
  val shl  : int * Int.int -> int   val shr : int * Int.int -> int
  val bit : int * Int.int -> bool   val testBit : int * Int.int -> bool
  val setBit : int * Int.int -> int   val clearBit : int * Int.int -> int
  val popcount : int -> Int.int   val bitLength : int -> Int.int
  val toBytes : int -> Word8Vector.vector
  val fromBytes : Word8Vector.vector -> int

  (* Basis INTEGER-style conveniences *)
  val zero : int   val one : int
  val isZero : int -> bool   val isEven : int -> bool   val isOdd : int -> bool
  val <  : int * int -> bool   val <= : int * int -> bool
  val >  : int * int -> bool   val >= : int * int -> bool
  val min : int * int -> int   val max : int * int -> int
  val div : int * int -> int   val mod : int * int -> int     (* floored *)
  val quot : int * int -> int  val rem : int * int -> int     (* truncated *)
  val sameSign : int * int -> bool

  (* host-integer spellings of sign, pow and toStringRadix *)
  val signum : int -> Int.int                   (* ~1, 0 or 1 *)
  val powInt : int * Int.int -> int
  val toStringBase : Int.int -> int -> string   (* radix 2..36 *)
  val log2 : int -> Int.int                     (* Domain for n <= 0 *)

  (* text and IntInf interop *)
  val fromStringRadix : Int.int -> string -> int option
  val fmt  : StringCvt.radix -> int -> string   (* as IntInf.fmt *)
  val scan : StringCvt.radix -> (char, 'a) StringCvt.reader -> (int, 'a) StringCvt.reader
  val toLarge   : int -> IntInf.int
  val fromLarge : IntInf.int -> int

  (* number-theory primitives *)
  val extGcd : int * int -> int * int * int     (* (g, x, y), a*x + b*y = g >= 0 *)
  val modInverse : int * int -> int option      (* NONE unless coprime; Div for m <= 0 *)
  val lcm : int * int -> int
  val isSquare : int -> bool
  val jacobi : int * int -> Int.int             (* (a/n), n odd and positive *)
  val isPrime : int -> bool                     (* isProbablePrime with all 12 bases *)
  val nextPrime : int -> int                    (* least prime above n *)

  (* more byte codecs *)
  val toBytesPadded   : int * Int.int -> Word8Vector.vector   (* fixed length; Size if too short *)
  val toBytesLE       : int -> Word8Vector.vector
  val fromBytesLE     : Word8Vector.vector -> int
  val toBytesSigned   : int -> Word8Vector.vector             (* minimal two's complement *)
  val fromBytesSigned : Word8Vector.vector -> int
end
```

### Integer conveniences and host-integer spellings

`int` is an equality type: the representation is canonical, so `a = b` is
numeric equality. `zero`, `one`, `isZero`, `isEven`, `isOdd`, the comparison
operators, `min`, `max`, `div`/`mod` (floored) and `quot`/`rem` (truncated)
match their `IntInf` namesakes, so code no longer needs
`compare (x, zero) = EQUAL` or `#2 (divMod (x, m))`.

If you write `open BigInt`, note that it now also shadows the host `<`, `<=`,
`>`, `>=`, `div`, `mod`, `min` and `max` (and brings in `quot` and `rem`), as
it always did `+`, `-`, `*`, `~`, `abs` and `compare`. A host-integer
expression such as `n < 2` with `n : Int.int` stops type-checking inside the
`open`; write `Int.< (n, 2)` there, or use the structure qualified
(`structure B = BigInt`), which is unaffected.

Four original functions take or return a bignum where the host integer is
the natural type: `sign`, the exponent of `pow`, the radix of `toStringRadix`
and the round count of `isProbablePrime`. They are unchanged; `signum`,
`powInt`, `toStringBase` and `isPrime` are the `Int.int` spellings.

### Text and IntInf interop

`fromStringRadix r s` is the inverse of `toStringBase r`: an optional `~`,
`-` or `+`, then digits of radix `r` (2..36) in either letter case. `fmt` and
`scan` follow `IntInf.fmt` and `IntInf.scan`: `fmt StringCvt.HEX` prints
upper-case digits, and `scan` skips leading whitespace, accepts a sign and
(for `HEX`) an optional `0x`/`0X`, and stops at the first non-digit.
`toLarge`/`fromLarge` convert to and from `IntInf.int`, and `log2 n` is the
floor of the base-2 logarithm. Those two conversions are the only place the
library itself uses `IntInf`; everything else is built on the fixed-width
`Word32`/`Word64`.

```sml
val n = valOf (BigInt.fromStringRadix 16 "CafeBabeDeadBeef")
val () = print (BigInt.fmt StringCvt.HEX n ^ "\n")        (* CAFEBABEDEADBEEF *)
val () = print (BigInt.toStringBase 36 n ^ "\n")          (* 334ql56mpsir3 *)
val SOME v = StringCvt.scanString (BigInt.scan StringCvt.HEX) "  ~0x1f rest"   (* ~31 *)
```

### Number-theory primitives

`extGcd (a, b)` returns `(g, x, y)` with `a*x + b*y = g = gcd (a, b)` and
`g >= 0`. `modInverse (a, m)` is `SOME x` with `a*x mod m = 1` and
`0 <= x < m`, or `NONE` when `a` and `m` share a factor (`Div` for `m <= 0`).
`lcm` is non-negative, `isSquare` tests for a perfect square, and
`jacobi (a, n)` is the Jacobi symbol for odd positive `n` (`Domain`
otherwise). `isPrime n` is `isProbablePrime (n, fromInt 12)`: a proof below
318665857834031151167461 and the Baillie-PSW test from there on.
`nextPrime n` is the least prime above `n`.

```sml
val p = BigInt.nextPrime (BigInt.powInt (BigInt.fromInt 10, 30))   (* 10^30 + 57 *)
val SOME d = BigInt.modInverse (BigInt.fromInt 17, BigInt.fromInt 3120)   (* 2753 *)
val (g, x, y) = BigInt.extGcd (BigInt.fromInt 240, BigInt.fromInt 46)     (* (2, ~9, 47) *)
```

### More byte codecs

`toBytesPadded (n, len)` writes the magnitude as exactly `len` big-endian
bytes (the I2OSP primitive of RFC 8017) and raises `Size` when it does not
fit. `toBytesLE`/`fromBytesLE` are the little-endian forms of
`toBytes`/`fromBytes`. `toBytesSigned` is the minimal big-endian two's
complement, which is the content of a DER INTEGER (`128` is `00 80`, `~128`
is `80`, `0` is `00`); `fromBytesSigned` reads it back, so negative values
round-trip.

### Cost and timing

For operands of `n` limbs (32 bits each; `m` for the smaller operand):

| Operation | Cost |
| --- | --- |
| `add`, `sub`, `compare`, bit operations, byte codecs | O(n) |
| `mul` | O(n * m) below 32 limbs, O(n^1.585) above |
| `divMod`, `quotRem` | O(m * (n - m)) |
| `toString`, `fromString` and the radix forms | O(n^2) |
| the same in radix 2, 4, 8, 16 or 32; `fmt`/`scan` in `BIN`, `OCT`, `HEX` | O(n) |
| `toLarge`, `fromLarge` | O(n log n), given linear `IntInf` shifts |
| `gcd`, `lcm` | one division, O(m * (n - m)), then one O(m) pass per bit of the shorter operand |
| `extGcd`, `modInverse` | O(n^2) |
| `modpow` | one O(n^2) multiply and reduction per exponent bit |

Nothing here is constant-time. The running time of every operation,
`modpow` and `modInverse` included, depends on the values of the operands,
so do not use this library where a secret exponent or key must be protected
from timing observation.

`isProbablePrime (n, rounds)` clamps `rounds` to 1..12: a count below 1 runs
one base, and a count outside the host `Int` range runs all 12.

### Roots, bit operations, and byte serialization

`isqrt n` is the floor of the square root (`Domain` for `n < 0`); `sqrt` is an
alias, and `nthRoot (k, n)` is the floor of the k-th root for `k >= 1` and
`n >= 0`. Both satisfy the usual flooring identity, e.g. `isqrt n` is the
greatest `r` with `r*r <= n`.

The bitwise operators `andb`, `orb`, `xorb` and `notb` treat each operand as an
**infinite two's-complement** bit string, so they agree with
`IntInf.andb`/`orb`/`xorb`/`notb` for every sign. Shifts are arithmetic:
`shl (n, k)` multiplies by `2^k` and `shr (n, k)` is a floored divide by `2^k`
(matching `IntInf.<<` and `IntInf.~>>`). `bit`/`testBit`, `setBit` and
`clearBit` address individual two's-complement bits (0-based from the LSB),
while `popcount` and `bitLength` report the set-bit count and bit-length of the
magnitude `|n|`.

`toBytes n` serializes the magnitude `|n|` to a **minimal big-endian, unsigned**
byte vector (no leading zero bytes; `0` becomes the empty vector), and
`fromBytes` reads such a vector back as a value `>= 0` -- convenient for crypto
interop. The round-trip `fromBytes (toBytes n) = n` holds for all `n >= 0`
(e.g. `256` <-> `[0wx01, 0wx00]`).

```sml
val () = print (BigInt.toString (BigInt.isqrt (valOf (BigInt.fromString "100000000000000000000"))) ^ "\n")
(* 10000000000 *)
val n  = BigInt.fromInt 256
val bs = BigInt.toBytes n                       (* #[0wx01, 0wx00] *)
val () = print (BigInt.toString (BigInt.fromBytes bs) ^ "\n")   (* 256 *)
```

### Example

```sml
val f100 = (* 100! *)
  let fun go (i, acc) = if i > 100 then acc else go (i + 1, BigInt.mul (acc, BigInt.fromInt i))
  in go (1, BigInt.fromInt 1) end
val () = print (BigInt.toString f100 ^ "\n")
(* 9332621544394415268169...000000000000000000000000  (158 digits) *)

(* textbook RSA with n=3233, e=17, d=413 *)
val c = BigInt.modpow (BigInt.fromInt 65, BigInt.fromInt 17, BigInt.fromInt 3233)   (* 2790 *)
val m = BigInt.modpow (c, BigInt.fromInt 413, BigInt.fromInt 3233)                  (* 65   *)

val () = print (Bool.toString (BigInt.isProbablePrime (valOf (BigInt.fromString "2305843009213693951"), BigInt.fromInt 12)) ^ "\n")
(* true: 2^61 - 1 is prime *)
```

`examples/demo.sml` runs all of the above; `make example` builds and runs it.

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run examples/demo.sml (100!, RSA, radix text, bytes)
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-bigint
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-bigint/bigint.mlb` from your own
`.mlb` (MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                       smlpkg manifest
Makefile                                      MLton + Poly/ML targets
.github/workflows/ci.yml                      CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-bigint/
  bigint.sig/.sml  arbitrary-precision signed integers
  sources.mlb      ordered source list
  bigint.mlb       public basis
examples/
  demo.sml         100!, 2^128, RSA round-trip, primality, modInverse, radix text, bytes
  sources.mlb
test/
  harness.sml  shared assertion harness
  test.sml     IntInf cross-check + goldens (3701 checks)
  entry.sml / main.sml
tools/polybuild  Poly/ML build wrapper
```

## Tests

3701 deterministic checks: an `IntInf` cross-check of `add`/`sub`/`mul`/`~`/
`abs`/`compare`/`divMod`/`quotRem`/`gcd` over a seeded random stream (including
values well beyond `Int` range and negatives), `fromString`/`toString` round-
trips in base 10 and radix 16/2, factorial goldens (20!, 50!, 100!), RSA-style
`modpow` vectors, primality over known primes, composites, and Carmichael
numbers (561, 1105, 1729, ...) and the A014233 pseudoprimes, integer roots (`isqrt`/`nthRoot` against an
`IntInf` oracle and exact powers), two's-complement bit operations and
arithmetic shifts cross-checked against `IntInf`, and big-endian
`toBytes`/`fromBytes` round-trips. On top of those: `mul`, `divMod`, `quotRem`,
`gcd`, `toString` and `pow` on operands of 32 to 300 limbs (the Karatsuba
range, all-ones limbs, powers of 2^32, unbalanced pairs, every sign
combination); division over dividends of 2-80 limbs and divisors of 1-40
limbs, including operands that force Algorithm D's add-back step; `modpow`
against an `IntInf` oracle on 256-, 1024- and 2048-bit odd and even moduli;
every radix from 2 to 36 in both directions, and `fmt`/`scan` against
`IntInf.fmt`/`IntInf.scan`; `extGcd`, `modInverse`, `lcm`, `isSquare`,
`jacobi` and `nextPrime` against direct references; padded, little-endian
and DER-style signed bytes; and the error paths (`Div`, `Domain`, `Size`) and
host-integer limits. A last group covers bit operations on negative
operands at every limb-boundary carry (against an oracle built from `div` and
`mod`, because Poly/ML's own `IntInf.andb` aborts on some of them), `gcd` and
`lcm` on operands of very different lengths, `toLarge`/`fromLarge` from 1 to
2,000 limbs, and the power-of-two radices up to 480,000 digits. Run `make all-tests` to verify identical
output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
