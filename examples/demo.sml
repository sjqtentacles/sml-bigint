(* demo.sml

   A small command-line demo for sml-bigint: prints 100!, a few derived
   quantities, and a textbook RSA encrypt/decrypt round-trip done entirely
   with modular exponentiation over big integers. *)

structure B = BigInt

fun line s = print (s ^ "\n")

fun fact n =
  let fun go (i, acc) = if i > n then acc else go (i + 1, B.mul (acc, B.fromInt i))
  in go (1, B.fromInt 1) end

val () = line "sml-bigint demo"
val () = line "==============="
val () = line ""

val f100 = fact 100
val () = line "100! ="
val () = line ("  " ^ B.toString f100)
val () = line ("  (" ^ Int.toString (String.size (B.toString f100)) ^ " decimal digits)")
val () = line ("  hex: " ^ B.toStringRadix (B.fromInt 16) f100)
val () = line ""

(* A power of two, in three radices. *)
val p = B.pow (B.fromInt 2, B.fromInt 128)
val () = line "2^128 ="
val () = line ("  dec: " ^ B.toString p)
val () = line ("  hex: " ^ B.toStringRadix (B.fromInt 16) p)
val () = line ""

(* Textbook RSA round-trip with the classic p=61, q=53 key.
     n = 3233, e = 17, d = 413, message m = 65.            *)
val n = B.fromInt 3233
val e = B.fromInt 17
val d = B.fromInt 413
val m = B.fromInt 65
val c = B.modpow (m, e, n)            (* encrypt: c = m^e mod n *)
val m' = B.modpow (c, d, n)           (* decrypt: m = c^d mod n *)
val () = line "RSA round-trip (n=3233, e=17, d=413):"
val () = line ("  message   m = " ^ B.toString m)
val () = line ("  cipher    c = m^e mod n = " ^ B.toString c)
val () = line ("  recovered     c^d mod n = " ^ B.toString m')
val () = line ("  round-trip ok: " ^ Bool.toString (B.compare (m, m') = EQUAL))
val () = line ""

(* A larger modular exponentiation and a primality check. *)
val () = line ("4^13 mod 497 = " ^ B.toString (B.modpow (B.fromInt 4, B.fromInt 13, B.fromInt 497)))
val mersenne = valOf (B.fromString "2305843009213693951")  (* 2^61 - 1 *)
val () = line ("isProbablePrime(2^61 - 1, 12) = "
               ^ Bool.toString (B.isProbablePrime (mersenne, B.fromInt 12)))
val () = line ("isProbablePrime(561, 12)      = "
               ^ Bool.toString (B.isProbablePrime (B.fromInt 561, B.fromInt 12)))

(* ---- number theory, text and byte helpers ---- *)
val () = line ""
val () = line "RSA key arithmetic with extGcd / modInverse / lcm:"
val p1 = B.nextPrime (B.powInt (B.fromInt 10, 30))
val q1 = B.nextPrime (B.powInt (B.fromInt 10, 31))
val n1 = B.mul (p1, q1)
val lambda = B.lcm (B.sub (p1, B.one), B.sub (q1, B.one))
val e1 = B.fromInt 65537
val d1 = valOf (B.modInverse (e1, lambda))
val msg = valOf (B.fromString "31415926535897932384626433832795028841971")
val c1 = B.modpow (msg, e1, n1)
val () = line ("  p = nextPrime (10^30) = " ^ B.toString p1)
val () = line ("  q = nextPrime (10^31) = " ^ B.toString q1)
val () = line ("  d = e^-1 mod lcm (p-1, q-1) = " ^ B.toString d1)
val () = line ("  e * d mod lambda = " ^ B.toString (B.mod (B.mul (e1, d1), lambda)))
val () = line ("  decrypt (encrypt m) = m: " ^ Bool.toString (B.modpow (c1, d1, n1) = msg))
val (g, x, y) = B.extGcd (B.fromInt 240, B.fromInt 46)
val () = line ("  extGcd (240, 46) = (" ^ B.toString g ^ ", " ^ B.toString x ^ ", " ^ B.toString y ^ ")")
val () = line ("  jacobi (1001 / 9907) = " ^ Int.toString (B.jacobi (B.fromInt 1001, B.fromInt 9907)))
val () = line ("  isSquare (p * p) = " ^ Bool.toString (B.isSquare (B.mul (p1, p1))))
val () = line ""

val () = line "Text in other radices:"
val cafe = valOf (B.fromStringRadix 16 "CafeBabeDeadBeef")
val () = line ("  fromStringRadix 16 \"CafeBabeDeadBeef\" = " ^ B.toString cafe)
val () = line ("  fmt HEX   = " ^ B.fmt StringCvt.HEX cafe)
val () = line ("  base 36   = " ^ B.toStringBase 36 cafe)
val () = line ("  log2      = " ^ Int.toString (B.log2 cafe))
val () = line ("  scan HEX \"  ~0x1f rest\" = "
               ^ (case StringCvt.scanString (B.scan StringCvt.HEX) "  ~0x1f rest" of
                      SOME v => B.toString v
                    | NONE => "NONE"))
val () = line ("  toLarge agrees with IntInf: "
               ^ Bool.toString (B.toLarge cafe = valOf (StringCvt.scanString (IntInf.scan StringCvt.HEX) "CafeBabeDeadBeef")))
val () = line ""

fun hexBytes v =
  String.concatWith " "
    (List.tabulate (Word8Vector.length v, fn i =>
       StringCvt.padLeft #"0" 2 (Word8.fmt StringCvt.HEX (Word8Vector.sub (v, i)))))
val () = line "Bytes:"
val () = line ("  toBytesPadded (65537, 8) = " ^ hexBytes (B.toBytesPadded (B.fromInt 65537, 8)))
val () = line ("  toBytesLE 65537          = " ^ hexBytes (B.toBytesLE (B.fromInt 65537)))
val () = line ("  toBytesSigned 128        = " ^ hexBytes (B.toBytesSigned (B.fromInt 128)))
val () = line ("  toBytesSigned ~128       = " ^ hexBytes (B.toBytesSigned (B.fromInt ~128)))
val () = line ("  fromBytesSigned [FF 7F]  = "
               ^ B.toString (B.fromBytesSigned (Word8Vector.fromList [0wxFF, 0wx7F])))
