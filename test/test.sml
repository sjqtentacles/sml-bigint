(* test.sml

   Deterministic test suite for sml-bigint.

   The arithmetic core is cross-checked against the Basis [IntInf] structure
   on a seeded pseudo-random stream of inputs (deterministic xorshift64, so
   MLton and Poly/ML exercise byte-for-byte identical cases).  Values are
   funnelled through [fromString]/[toString], so those round-trips are tested
   implicitly on every case in addition to the explicit checks below. *)

structure Tests =
struct

  structure B = BigInt

  (* ---- deterministic PRNG (xorshift64) ---- *)
  val seed = ref (0wx9E3779B97F4A7C15 : Word64.word)
  fun nextW () =
    let
      val x0 = !seed
      val x1 = Word64.xorb (x0, Word64.<< (x0, 0w13))
      val x2 = Word64.xorb (x1, Word64.>> (x1, 0w7))
      val x3 = Word64.xorb (x2, Word64.<< (x2, 0w17))
    in
      seed := x3; x3
    end

  val two64 = IntInf.<< (1, 0w64)

  fun randMag nwords =
    let
      fun loop (i, acc) =
        if i >= nwords then acc
        else loop (i + 1, acc * two64 + Word64.toLargeInt (nextW ()))
    in
      loop (0, 0)
    end

  (* A signed IntInf with 1..4 64-bit limbs, i.e. well beyond Int range. *)
  fun randVal () =
    let
      val nw = 1 + Word64.toInt (Word64.mod (nextW (), 0w4))
      val m = randMag nw
      val neg = Word64.andb (nextW (), 0w1) = 0w1
    in
      if neg then IntInf.~ m else m
    end

  fun s (i : IntInf.int) = IntInf.toString i
  fun toB (i : IntInf.int) = valOf (B.fromString (IntInf.toString i))
  fun fromS x = valOf (B.fromString x)
  fun ordStr LESS = "LESS" | ordStr EQUAL = "EQUAL" | ordStr GREATER = "GREATER"

  (* Two's-complement bit operations on IntInf, by arithmetic only.  The
     oracles below use these instead of [IntInf.andb]/[orb]/[xorb]/[notb]
     whenever an operand can be negative: Poly/ML 5.9.2 aborts the process
     inside its own [IntInf.andb] and [IntInf.xorb] for some negative
     operands (e.g. andb (~(2^64 - 1), notb 1)), which would take the whole
     test binary down with no fault in BigInt.  Floored [div]/[mod] by 2
     are the two's-complement shift and low bit for either sign, and the
     recursion stops at 0 or ~1, where every remaining bit is the sign. *)
  fun bitwiseI (f : bool * bool -> bool) (a : IntInf.int, b : IntInf.int) : IntInf.int =
    if (a = 0 orelse a = ~1) andalso (b = 0 orelse b = ~1)
    then (if f (a < 0, b < 0) then ~1 else 0)
    else 2 * bitwiseI f (IntInf.div (a, 2), IntInf.div (b, 2))
         + (if f (IntInf.mod (a, 2) = 1, IntInf.mod (b, 2) = 1) then 1 else 0)
  val andI = bitwiseI (fn (x, y) => x andalso y)
  val orI  = bitwiseI (fn (x, y) => x orelse y)
  val xorI = bitwiseI (fn (x, y) => x <> y)
  fun notI (a : IntInf.int) : IntInf.int = ~a - 1
  fun testBitI (a : IntInf.int, i) = IntInf.mod (IntInf.div (a, IntInf.pow (2, i)), 2) = 1
  fun setBitI (a : IntInf.int, i) = if testBitI (a, i) then a else a + IntInf.pow (2, i)
  fun clearBitI (a : IntInf.int, i) = if testBitI (a, i) then a - IntInf.pow (2, i) else a

  (* ---- cross-check against IntInf ---- *)
  fun crossCheck () =
    let
      val () = Harness.section "IntInf cross-check (add/sub/mul/neg/compare/div/gcd)"
      fun one k =
        let
          val a = randVal ()
          val b = randVal ()
          val ba = toB a
          val bb = toB b
          val si = Int.toString k
          val () = Harness.checkString ("add #" ^ si) (s (a + b), B.toString (B.add (ba, bb)))
          val () = Harness.checkString ("sub #" ^ si) (s (a - b), B.toString (B.sub (ba, bb)))
          val () = Harness.checkString ("mul #" ^ si) (s (a * b), B.toString (B.mul (ba, bb)))
          val () = Harness.checkString ("neg #" ^ si) (s (IntInf.~ a), B.toString (B.~ ba))
          val () = Harness.checkString ("abs #" ^ si) (s (IntInf.abs a), B.toString (B.abs ba))
          val () = Harness.checkString ("cmp #" ^ si)
                     (ordStr (IntInf.compare (a, b)), ordStr (B.compare (ba, bb)))
          val b' = if b = 0 then 1 else b
          val bb' = toB b'
          val () = Harness.checkString ("divMod q #" ^ si) (s (IntInf.div (a, b')), B.toString (#1 (B.divMod (ba, bb'))))
          val () = Harness.checkString ("divMod r #" ^ si) (s (IntInf.mod (a, b')), B.toString (#2 (B.divMod (ba, bb'))))
          val () = Harness.checkString ("quotRem q #" ^ si) (s (IntInf.quot (a, b')), B.toString (#1 (B.quotRem (ba, bb'))))
          val () = Harness.checkString ("quotRem r #" ^ si) (s (IntInf.rem (a, b')), B.toString (#2 (B.quotRem (ba, bb'))))
          val ag = IntInf.abs a
          val bg = IntInf.abs b
          fun gcdI (x, y) = if y = 0 then x else gcdI (y, x mod y)
          val () = Harness.checkString ("gcd #" ^ si) (s (gcdI (ag, bg)), B.toString (B.gcd (ba, bb)))
        in () end
      fun loop k = if k > 40 then () else (one k; loop (k + 1))
    in loop 1 end

  (* ---- conversions and string round-trips ---- *)
  fun conversions () =
    let
      val () = Harness.section "Conversions and string round-trips"
      val () = Harness.checkString "toString 0" ("0", B.toString (B.fromInt 0))
      val () = Harness.checkString "toString 12345" ("12345", B.toString (B.fromInt 12345))
      val () = Harness.checkString "toString ~9999" ("~9999", B.toString (B.fromInt ~9999))
      val () = Harness.checkBool   "toInt 42" (true, B.toInt (B.fromInt 42) = SOME 42)
      val () = Harness.checkBool   "toInt 0" (true, B.toInt (B.fromInt 0) = SOME 0)
      val () = Harness.checkBool   "toInt ~123456" (true, B.toInt (B.fromInt ~123456) = SOME ~123456)
      val () = Harness.checkBool   "fromString empty -> NONE" (true, not (isSome (B.fromString "")))
      val () = Harness.checkBool   "fromString 12a -> NONE" (true, not (isSome (B.fromString "12a")))
      val () = Harness.checkBool   "fromString '-' -> NONE" (true, not (isSome (B.fromString "-")))
      val () = Harness.checkBool   "fromString '~~1' -> NONE" (true, not (isSome (B.fromString "~~1")))
      val () = Harness.checkString "fromString +7" ("7", B.toString (fromS "+7"))
      val () = Harness.checkString "fromString ~7" ("~7", B.toString (fromS "~7"))
      val () = Harness.checkString "fromString -7" ("~7", B.toString (fromS "-7"))
      val () = Harness.checkString "fromString ~0 normalizes" ("0", B.toString (fromS "~0"))
      val () = Harness.checkString "fromString leading zeros" ("42", B.toString (fromS "00042"))
      val big = "123456789012345678901234567890123456789"
      val () = Harness.checkString "round-trip big base10" (big, B.toString (fromS big))
      val bigNeg = "~98765432109876543210987654321"
      val () = Harness.checkString "round-trip neg base10" (bigNeg, B.toString (fromS bigNeg))
    in () end

  (* ---- radix output ---- *)
  fun radix () =
    let
      val () = Harness.section "Radix output (16 and 2)"
      val () = Harness.checkString "hex 255" ("ff", B.toStringRadix (B.fromInt 16) (B.fromInt 255))
      val () = Harness.checkString "hex 0" ("0", B.toStringRadix (B.fromInt 16) (B.fromInt 0))
      val () = Harness.checkString "hex 4096" ("1000", B.toStringRadix (B.fromInt 16) (B.fromInt 4096))
      val () = Harness.checkString "hex neg 255" ("~ff", B.toStringRadix (B.fromInt 16) (B.fromInt ~255))
      val () = Harness.checkString "bin 10" ("1010", B.toStringRadix (B.fromInt 2) (B.fromInt 10))
      val () = Harness.checkString "bin neg 6" ("~110", B.toStringRadix (B.fromInt 2) (B.fromInt ~6))
      fun one k =
        let
          val v = randVal ()
          val hex = String.map Char.toLower (IntInf.fmt StringCvt.HEX v)
          val bin = IntInf.fmt StringCvt.BIN v
          val si = Int.toString k
        in
          Harness.checkString ("hex vs IntInf #" ^ si) (hex, B.toStringRadix (B.fromInt 16) (toB v));
          Harness.checkString ("bin vs IntInf #" ^ si) (bin, B.toStringRadix (B.fromInt 2) (toB v))
        end
      fun loop k = if k > 10 then () else (one k; loop (k + 1))
    in loop 1 end

  (* ---- pow / gcd ---- *)
  fun powGcd () =
    let
      val () = Harness.section "pow and gcd"
      val () = Harness.checkString "2^10" ("1024", B.toString (B.pow (B.fromInt 2, B.fromInt 10)))
      val () = Harness.checkString "10^20" ("100000000000000000000", B.toString (B.pow (B.fromInt 10, B.fromInt 20)))
      val () = Harness.checkString "3^0" ("1", B.toString (B.pow (B.fromInt 3, B.fromInt 0)))
      val () = Harness.checkString "(~2)^3" ("~8", B.toString (B.pow (B.fromInt ~2, B.fromInt 3)))
      val () = Harness.checkString "(~2)^4" ("16", B.toString (B.pow (B.fromInt ~2, B.fromInt 4)))
      val () = Harness.checkString "gcd(1071,462)" ("21", B.toString (B.gcd (B.fromInt 1071, B.fromInt 462)))
      val () = Harness.checkString "gcd(0,5)" ("5", B.toString (B.gcd (B.fromInt 0, B.fromInt 5)))
      val () = Harness.checkString "gcd(5,0)" ("5", B.toString (B.gcd (B.fromInt 5, B.fromInt 0)))
      val () = Harness.checkString "gcd(0,0)" ("0", B.toString (B.gcd (B.fromInt 0, B.fromInt 0)))
      val () = Harness.checkString "gcd(~12,18)" ("6", B.toString (B.gcd (B.fromInt ~12, B.fromInt 18)))
      val () = Harness.checkString "gcd(2^128-1, 2^96-1)"
                 ("4294967295",
                  B.toString (B.gcd (fromS "340282366920938463463374607431768211455",
                                     fromS "79228162514264337593543950335")))
    in () end

  (* ---- modpow ---- *)
  fun modpowTests () =
    let
      val () = Harness.section "modpow (RSA-style vectors)"
      fun mp (b, e, m) = B.toString (B.modpow (B.fromInt b, B.fromInt e, B.fromInt m))
      val () = Harness.checkString "4^13 mod 497" ("445", mp (4, 13, 497))
      val () = Harness.checkString "65^17 mod 3233" ("2790", mp (65, 17, 3233))
      val () = Harness.checkString "2790^413 mod 3233" ("65", mp (2790, 413, 3233))
      val () = Harness.checkString "2^1000 mod 1e9+7" ("688423210", mp (2, 1000, 1000000007))
      val () = Harness.checkString "3^1000000 mod 1e9+7" ("64935414", mp (3, 1000000, 1000000007))
      val () = Harness.checkString "modpow base reduced" ("445",
                 B.toString (B.modpow (B.fromInt 4, B.fromInt 13, B.fromInt 497)))
      (* (~4)^2 = 16; the base is reduced mod 497 first, giving the same 16 *)
      val () = Harness.checkString "modpow negative base" ("16",
                 B.toString (B.modpow (B.fromInt ~4, B.fromInt 2, B.fromInt 497)))
    in () end

  (* ---- factorial goldens ---- *)
  fun factorials () =
    let
      val () = Harness.section "factorial goldens"
      fun fact n =
        let fun go (i, acc) = if i > n then acc else go (i + 1, B.mul (acc, B.fromInt i))
        in go (1, B.fromInt 1) end
      val g20 = "2432902008176640000"
      val g50 = "30414093201713378043612608166064768844377641568960512000000000000"
      val g100 = "93326215443944152681699238856266700490715968264381621468592963895217"
               ^ "599993229915608941463976156518286253697920827223758251185210916864"
               ^ "000000000000000000000000"
      val () = Harness.checkString "20!" (g20, B.toString (fact 20))
      val () = Harness.checkString "50!" (g50, B.toString (fact 50))
      val () = Harness.checkString "100!" (g100, B.toString (fact 100))
    in () end

  (* ---- Miller-Rabin ---- *)
  fun primality () =
    let
      val () = Harness.section "Miller-Rabin primality"
      val rounds = B.fromInt 12
      val primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 97, 101, 7919, 104729, 1000003]
      val () = app (fn p =>
                 Harness.checkBool ("prime " ^ Int.toString p)
                   (true, B.isProbablePrime (B.fromInt p, rounds))) primes
      (* small composites and Carmichael numbers (which fool Fermat) *)
      val composites = [0, 1, 4, 6, 8, 9, 15, 21, 25, 100, 561, 1105, 1729, 2465, 2821, 6601, 1000000]
      val () = app (fn c =>
                 Harness.checkBool ("composite " ^ Int.toString c)
                   (false, B.isProbablePrime (B.fromInt c, rounds))) composites
      val () = Harness.checkBool "large prime 2^61-1"
                 (true, B.isProbablePrime (fromS "2305843009213693951", rounds))
      val () = Harness.checkBool "large composite 1000000007*1000000009"
                 (false, B.isProbablePrime (B.mul (fromS "1000000007", fromS "1000000009"), rounds))
      (* OEIS A014233 terms 12 and 13: composites that are strong probable
         primes to all twelve bases 2..37, so only the Lucas step rejects them *)
      val psi12 = "318665857834031151167461"
      val () = Harness.checkString "psi12 = 399165290221 * 798330580441"
                 (psi12, B.toString (B.mul (fromS "399165290221", fromS "798330580441")))
      val () = Harness.checkBool "composite psi12"
                 (false, B.isProbablePrime (fromS psi12, rounds))
      val () = Harness.checkBool "composite psi12, rounds above the table size"
                 (false, B.isProbablePrime (fromS psi12, fromS "100000000000000000000"))
      val () = Harness.checkBool "composite psi13"
                 (false, B.isProbablePrime (fromS "3317044064679887385961981", rounds))
      (* primes above the Lucas threshold must still be accepted *)
      fun mersenne k = B.sub (B.pow (B.fromInt 2, B.fromInt k), B.fromInt 1)
      val () = app (fn k =>
                 Harness.checkBool ("prime 2^" ^ Int.toString k ^ "-1")
                   (true, B.isProbablePrime (mersenne k, rounds))) [89, 107, 127, 521]
      val () = Harness.checkBool "prime 2^255-19"
                 (true, B.isProbablePrime
                          (B.sub (B.pow (B.fromInt 2, B.fromInt 255), B.fromInt 19), rounds))
      val () = app (fn k =>
                 Harness.checkBool ("prime 10^24+" ^ Int.toString k)
                   (true, B.isProbablePrime
                            (B.add (B.pow (B.fromInt 10, B.fromInt 24), B.fromInt k), rounds)))
                   [7, 49, 121, 177]
      val () = Harness.checkBool "composite (2^89-1)^2"
                 (false, B.isProbablePrime (B.mul (mersenne 89, mersenne 89), rounds))
      val () = Harness.checkBool "composite (2^89-1)*(2^107-1)"
                 (false, B.isProbablePrime (B.mul (mersenne 89, mersenne 107), rounds))
    in () end

  (* ---- integer roots ---- *)
  fun isqrtOracle (n : IntInf.int) =
    if n < 0 then raise Domain
    else if n = 0 then 0
    else
      let fun loop x =
            let val y = IntInf.div (x + IntInf.div (n, x), 2)
            in if y < x then loop y else x end
      in loop n end

  fun roots () =
    let
      val () = Harness.section "integer roots (isqrt / nthRoot)"
      (* small n against the IntInf oracle *)
      fun smallSqrt n =
        Harness.checkString ("isqrt " ^ Int.toString n)
          (s (isqrtOracle (IntInf.fromInt n)), B.toString (B.isqrt (B.fromInt n)))
      val () = List.app smallSqrt [0,1,2,3,4,5,8,9,10,15,16,24,25,26,99,100,101,1000000]
      (* exact squares and one-below *)
      fun exact k =
        let
          val n = B.mul (B.fromInt k, B.fromInt k)
        in
          Harness.checkString ("isqrt " ^ Int.toString k ^ "^2") (Int.toString k, B.toString (B.isqrt n));
          if k > 0 then
            Harness.checkString ("isqrt " ^ Int.toString k ^ "^2-1")
              (Int.toString (k - 1), B.toString (B.isqrt (B.sub (n, B.fromInt 1))))
          else ()
        end
      val () = List.app exact [0,1,2,7,10,99,123,1000,46341]
      (* large isqrt against oracle on random magnitudes *)
      fun bigSqrt j =
        let val v = IntInf.abs (randVal ())
        in Harness.checkString ("isqrt big #" ^ Int.toString j)
             (s (isqrtOracle v), B.toString (B.isqrt (toB v))) end
      val () = let fun loop j = if j > 10 then () else (bigSqrt j; loop (j + 1)) in loop 1 end
      (* nthRoot: exact k-th powers and one-below *)
      fun nthExact (k, b) =
        let
          val n = B.pow (B.fromInt b, B.fromInt k)
        in
          Harness.checkString ("nthRoot(" ^ Int.toString k ^ ", " ^ Int.toString b ^ "^k)")
            (Int.toString b, B.toString (B.nthRoot (k, n)));
          Harness.checkString ("nthRoot(" ^ Int.toString k ^ ", " ^ Int.toString b ^ "^k-1)")
            (Int.toString (b - 1), B.toString (B.nthRoot (k, B.sub (n, B.fromInt 1))))
        end
      val () = List.app nthExact [(3,2),(3,10),(4,7),(5,3),(7,2),(3,1000),(2,99)]
      val () = Harness.checkString "nthRoot(1,n)=n" ("12345", B.toString (B.nthRoot (1, B.fromInt 12345)))
      val () = Harness.checkString "nthRoot(3,0)" ("0", B.toString (B.nthRoot (3, B.fromInt 0)))
      (* k at and past the bit length of n: the root is 1 as soon as n < 2^k *)
      val two40 = B.pow (B.fromInt 2, B.fromInt 40)
      val () = Harness.checkString "nthRoot(40,2^40)" ("2", B.toString (B.nthRoot (40, two40)))
      val () = Harness.checkString "nthRoot(41,2^40)" ("1", B.toString (B.nthRoot (41, two40)))
      val () = Harness.checkString "nthRoot(40,2^40-1)"
                 ("1", B.toString (B.nthRoot (40, B.sub (two40, B.fromInt 1))))
      val () = Harness.checkString "nthRoot(2,1)" ("1", B.toString (B.nthRoot (2, B.fromInt 1)))
      val () = Harness.checkString "nthRoot(2,3)" ("1", B.toString (B.nthRoot (2, B.fromInt 3)))
      val () = Harness.checkString "nthRoot(maxInt,5)"
                 ("1", B.toString (B.nthRoot (valOf Int.maxInt, B.fromInt 5)))
      val () = Harness.checkRaises "isqrt(~1) raises" (fn () => B.isqrt (B.fromInt ~1))
      val () = Harness.checkRaises "nthRoot(0,n) raises" (fn () => B.nthRoot (0, B.fromInt 5))
      val () = Harness.checkRaises "nthRoot(2,~4) raises" (fn () => B.nthRoot (2, B.fromInt ~4))
    in () end

  (* ---- bitwise operations vs IntInf ---- *)
  fun bitwise () =
    let
      val () = Harness.section "bitwise ops vs IntInf (two's complement)"
      fun one k =
        let
          val a = randVal ()
          val b = randVal ()
          val ba = toB a and bb = toB b
          val si = Int.toString k
        in
          Harness.checkString ("andb #" ^ si) (s (andI (a, b)), B.toString (B.andb (ba, bb)));
          Harness.checkString ("orb #"  ^ si) (s (orI (a, b)), B.toString (B.orb  (ba, bb)));
          Harness.checkString ("xorb #" ^ si) (s (xorI (a, b)), B.toString (B.xorb (ba, bb)));
          Harness.checkString ("notb #" ^ si) (s (notI a), B.toString (B.notb ba))
        end
      val () = let fun loop k = if k > 30 then () else (one k; loop (k + 1)) in loop 1 end
      (* fixed sign-mix vectors *)
      fun fixed (a, b) =
        let val nm = Int.toString a ^ "," ^ Int.toString b in
          Harness.checkString ("andb " ^ nm) (s (andI (IntInf.fromInt a, IntInf.fromInt b)),
            B.toString (B.andb (B.fromInt a, B.fromInt b)));
          Harness.checkString ("orb " ^ nm) (s (orI (IntInf.fromInt a, IntInf.fromInt b)),
            B.toString (B.orb (B.fromInt a, B.fromInt b)));
          Harness.checkString ("xorb " ^ nm) (s (xorI (IntInf.fromInt a, IntInf.fromInt b)),
            B.toString (B.xorb (B.fromInt a, B.fromInt b)))
        end
      val () = List.app fixed [(12,10),(~12,10),(12,~10),(~12,~10),(0,~1),(255,256),(~1,~1)]
    in () end

  (* ---- shifts vs IntInf ---- *)
  fun shifts () =
    let
      val () = Harness.section "shifts vs IntInf (<< and ~>>)"
      val amts = [0,1,2,7,8,31,32,33,63,64]
      fun one k =
        let
          val a = randVal ()
          val ba = toB a
          val si = Int.toString k
          fun perAmt amt =
            let val w = Word.fromInt amt in
              Harness.checkString ("shl #" ^ si ^ " by " ^ Int.toString amt)
                (s (IntInf.<< (a, w)), B.toString (B.shl (ba, amt)));
              (* Oracle for arithmetic (floored) right shift is `IntInf.div` by
                 2^amt, which floors toward negative infinity and is identical on
                 both compilers. `IntInf.~>>` is NOT used here: Poly/ML 5.9.2's
                 `IntInf.~>>` is buggy for large negatives (it truncates toward
                 zero, disagreeing with MLton and with the floor semantics that
                 `B.shr` correctly implements). *)
              Harness.checkString ("shr #" ^ si ^ " by " ^ Int.toString amt)
                (s (IntInf.div (a, IntInf.pow (2, amt))), B.toString (B.shr (ba, amt)))
            end
        in List.app perAmt amts end
      val () = let fun loop k = if k > 8 then () else (one k; loop (k + 1)) in loop 1 end
      val () = Harness.checkRaises "shl negative amount raises" (fn () => B.shl (B.fromInt 1, ~1))
      val () = Harness.checkRaises "shr negative amount raises" (fn () => B.shr (B.fromInt 1, ~1))
    in () end

  (* ---- single-bit ops, popcount, bitLength ---- *)
  fun bitProbes () =
    let
      val () = Harness.section "bit / setBit / clearBit / popcount / bitLength"
      fun bitOracle (a, i) = IntInf.andb (IntInf.~>> (a, Word.fromInt i), 1) = 1
      fun popOracle a =
        let fun loop (x, acc) = if x = 0 then acc
              else loop (IntInf.~>> (x, 0w1), acc + (if IntInf.andb (x, 1) = 1 then 1 else 0))
        in loop (IntInf.abs a, 0) end
      fun blOracle a =
        let fun loop (x, acc) = if x = 0 then acc else loop (IntInf.~>> (x, 0w1), acc + 1)
        in loop (IntInf.abs a, 0) end
      fun one k =
        let
          val a = IntInf.abs (randVal ())
          val ba = toB a
          val si = Int.toString k
          val () = List.app (fn i =>
                     Harness.checkBool ("bit #" ^ si ^ " @" ^ Int.toString i)
                       (bitOracle (a, i), B.bit (ba, i))) [0,1,5,30,31,32,63,64,100]
          val () = Harness.checkInt ("popcount #" ^ si) (popOracle a, B.popcount ba)
          val () = Harness.checkInt ("bitLength #" ^ si) (blOracle a, B.bitLength ba)
          (* setBit/clearBit against an arithmetic oracle (no IntInf.notb
             mask: see [bitwiseI]) *)
          val i = 1 + Word64.toInt (Word64.mod (nextW (), 0w80))
          val () = Harness.checkString ("setBit #" ^ si) (s (setBitI (a, i)), B.toString (B.setBit (ba, i)))
          val () = Harness.checkString ("clearBit #" ^ si)
                     (s (clearBitI (a, i)), B.toString (B.clearBit (ba, i)))
        in () end
      val () = let fun loop k = if k > 15 then () else (one k; loop (k + 1)) in loop 1 end
      val () = Harness.checkInt "bitLength 0" (0, B.bitLength (B.fromInt 0))
      val () = Harness.checkInt "popcount 0" (0, B.popcount (B.fromInt 0))
      val () = Harness.checkInt "bitLength 255" (8, B.bitLength (B.fromInt 255))
      val () = Harness.checkInt "popcount 255" (8, B.popcount (B.fromInt 255))
      val () = Harness.checkBool "testBit 6@1" (true, B.testBit (B.fromInt 6, 1))
      val () = Harness.checkBool "testBit 6@0" (false, B.testBit (B.fromInt 6, 0))
    in () end

  (* ---- byte serialization ---- *)
  fun bytes () =
    let
      val () = Harness.section "toBytes / fromBytes (big-endian, unsigned)"
      fun toInts v = List.tabulate (Word8Vector.length v, fn i => Word8.toInt (Word8Vector.sub (v, i)))
      fun ofInts xs = Word8Vector.fromList (List.map Word8.fromInt xs)
      (* known vectors *)
      val () = Harness.checkIntList "toBytes 0" ([], toInts (B.toBytes (B.fromInt 0)))
      val () = Harness.checkIntList "toBytes 1" ([1], toInts (B.toBytes (B.fromInt 1)))
      val () = Harness.checkIntList "toBytes 255" ([255], toInts (B.toBytes (B.fromInt 255)))
      val () = Harness.checkIntList "toBytes 256" ([1,0], toInts (B.toBytes (B.fromInt 256)))
      val () = Harness.checkIntList "toBytes 65535" ([255,255], toInts (B.toBytes (B.fromInt 65535)))
      val () = Harness.checkIntList "toBytes 16777216" ([1,0,0,0], toInts (B.toBytes (B.fromInt 16777216)))
      val () = Harness.checkIntList "toBytes |~256|" ([1,0], toInts (B.toBytes (B.fromInt ~256)))
      (* fromBytes known *)
      val () = Harness.checkString "fromBytes []" ("0", B.toString (B.fromBytes (ofInts [])))
      val () = Harness.checkString "fromBytes [1,0]" ("256", B.toString (B.fromBytes (ofInts [1,0])))
      val () = Harness.checkString "fromBytes leading zeros" ("1", B.toString (B.fromBytes (ofInts [0,0,1])))
      val () = Harness.checkString "fromBytes [255,255]" ("65535", B.toString (B.fromBytes (ofInts [255,255])))
      (* round-trips for n >= 0 *)
      fun one k =
        let
          val a = IntInf.abs (randVal ())
          val ba = toB a
          val si = Int.toString k
        in
          Harness.checkString ("roundtrip #" ^ si) (s a, B.toString (B.fromBytes (B.toBytes ba)))
        end
      val () = let fun loop k = if k > 20 then () else (one k; loop (k + 1)) in loop 1 end
    in () end

  (* ---- property-based tests (sml-check) ---- *)
  fun properties () =
    let
      val () = Harness.section "Properties (sml-check)"

      (* Generator: a signed arbitrary-magnitude IntInf, built from 4 base-10^9
         chunks plus a sign bit (up to ~36 decimal digits, comfortably inside
         the 40-digit budget). This mirrors this file's own randVal/randMag
         chunking idea above, but as an sml-check generator, so it is
         seeded/shrinkable and reproducible. *)
      val chunk = Check.choose (0, 999999999)   (* 9 decimal digits per chunk, safe on MLton's 32-bit default int *)
      val genMag = Check.listOfLen 4 chunk        (* up to ~36 digits *)
      val genSign = Check.bool
      val genBigIntInf : IntInf.int Check.gen =
        Check.map
          (fn (chunks, neg) =>
             let val mag = List.foldl (fn (c, acc) => acc * 1000000000 + IntInf.fromInt c) 0 chunks
             in if neg andalso mag <> 0 then IntInf.~ mag else mag end)
          (Check.tuple2 (genMag, genSign))

      val genPair = Check.tuple2 (genBigIntInf, genBigIntInf)
      fun showPair (a, b) = s a ^ ", " ^ s b

      (* a + b - b = a *)
      val () =
        Harness.check "prop: a + b - b = a"
          (case Check.quickCheck
                  (Check.forAll genPair showPair
                     (fn (a, b) =>
                        let val ba = toB a and bb = toB b
                        in B.toString (B.sub (B.add (ba, bb), bb)) = B.toString ba end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* a * b commutes *)
      val () =
        Harness.check "prop: a * b commutes"
          (case Check.quickCheck
                  (Check.forAll genPair showPair
                     (fn (a, b) =>
                        let val ba = toB a and bb = toB b
                        in B.compare (B.mul (ba, bb), B.mul (bb, ba)) = EQUAL end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* toString/fromString round-trips *)
      val () =
        Harness.check "prop: toString/fromString round-trips"
          (case Check.quickCheck
                  (Check.forAll genBigIntInf s
                     (fn a =>
                        let val ba = toB a
                        in B.toString (valOf (B.fromString (B.toString ba))) = B.toString ba end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)

      (* compare agrees with IntInf compare *)
      val () =
        Harness.check "prop: compare agrees with IntInf compare"
          (case Check.quickCheck
                  (Check.forAll genPair showPair
                     (fn (a, b) =>
                        let val ba = toB a and bb = toB b
                        in B.compare (ba, bb) = IntInf.compare (a, b) end)) of
               Check.Passed _ => true
             | Check.Failed _ => false)
    in () end

  (* ======================================================================
     Checks added with the Knuth division, Montgomery modpow, chunked radix
     conversion and the Basis-parity API.
     ====================================================================== *)

  val two32 : IntInf.int = IntInf.pow (2, 32)
  val limbMax : IntInf.int = two32 - 1
  val limbHigh : IntInf.int = IntInf.pow (2, 31)

  fun randLimb () = Word64.toLargeInt (Word64.andb (nextW (), 0wxFFFFFFFF))
  fun randBelow n = Word64.toInt (Word64.mod (nextW (), Word64.fromInt n))
  fun coin () = randBelow 2 = 1

  (* limbs that sit on the carry and borrow boundaries *)
  fun edgeLimb () =
    case randBelow 8 of
        0 => 0
      | 1 => 1
      | 2 => limbHigh - 1
      | 3 => limbHigh
      | 4 => limbMax
      | 5 => limbMax - 1
      | _ => randLimb ()

  (* a non-negative value of exactly n base-2^32 limbs *)
  fun limbsVal gen n =
    let
      fun loop (i, acc) = if i >= n then acc else loop (i + 1, acc * two32 + gen ())
      val top = gen ()
    in
      loop (1, if top = 0 then 1 else top)
    end
  fun randLimbs n = limbsVal randLimb n
  fun edgeLimbs n = limbsVal edgeLimb n
  fun signed x = if coin () then IntInf.~ x else x

  fun pairStr (a, b) = B.toString a ^ " " ^ B.toString b
  fun pairStrI (a : IntInf.int, b : IntInf.int) = s a ^ " " ^ s b
  fun gcdI (x : IntInf.int, y : IntInf.int) : IntInf.int =
    if y = 0 then IntInf.abs x else gcdI (y, IntInf.mod (x, y))
  fun raisesDiv f = (ignore (f ()); false) handle Div => true | _ => false
  fun raisesDomain f = (ignore (f ()); false) handle Domain => true | _ => false
  fun raisesSize f = (ignore (f ()); false) handle Size => true | _ => false
  fun toInts v = List.tabulate (Word8Vector.length v, fn i => Word8.toInt (Word8Vector.sub (v, i)))
  fun ofInts xs = Word8Vector.fromList (List.map Word8.fromInt xs)
  fun eqB (x, y) = B.compare (x, y) = EQUAL

  (* ---- operands large enough to reach Karatsuba ---- *)
  fun bigOperands () =
    let
      val () = Harness.section "IntInf cross-check on 32..300-limb operands"
      fun checkPair label (a, b) =
        let
          val ba = toB a and bb = toB b
          val () = Harness.checkString (label ^ " mul") (s (a * b), B.toString (B.mul (ba, bb)))
          val () = Harness.checkString (label ^ " divMod")
                     (pairStrI (IntInf.divMod (a, b)), pairStr (B.divMod (ba, bb)))
          val () = Harness.checkString (label ^ " quotRem")
                     (pairStrI (IntInf.quotRem (a, b)), pairStr (B.quotRem (ba, bb)))
          val () = Harness.checkString (label ^ " divMod swapped")
                     (pairStrI (IntInf.divMod (b, a)), pairStr (B.divMod (bb, ba)))
          val () = Harness.checkString (label ^ " gcd") (s (gcdI (a, b)), B.toString (B.gcd (ba, bb)))
          val () = Harness.checkString (label ^ " product / factor")
                     (pairStrI (a, 0), pairStr (B.divMod (B.mul (ba, bb), bb)))
        in () end
      val sizes = [32, 33, 64, 65, 129, 300]
      fun signs label (a, b) =
        ( checkPair (label ^ " ++") (a, b)
        ; checkPair (label ^ " +-") (a, IntInf.~ b)
        ; checkPair (label ^ " -+") (IntInf.~ a, b)
        ; checkPair (label ^ " --") (IntInf.~ a, IntInf.~ b) )
      (* balanced, all four sign combinations *)
      val () = List.app (fn n =>
                 signs ("random " ^ Int.toString n ^ "x" ^ Int.toString n)
                       (randLimbs n, randLimbs n)) sizes
      (* unbalanced *)
      val () = List.app (fn (n, m) =>
                 signs ("random " ^ Int.toString n ^ "x" ^ Int.toString m)
                       (randLimbs n, randLimbs m))
                 [(32, 300), (300, 32), (33, 64), (65, 129), (1, 300), (31, 33), (129, 300)]
      (* all-ones limbs, single-bit values 2^(32k) and 2^(32k) - 1 *)
      fun ones n = IntInf.pow (2, 32 * n) - 1
      fun bitAt n = IntInf.pow (2, 32 * n)
      val () = List.app (fn n =>
                 let val sn = Int.toString n
                 in
                   checkPair ("ones " ^ sn ^ " x ones " ^ sn) (ones n, ones n);
                   checkPair ("ones " ^ sn ^ " x random") (ones n, signed (randLimbs n));
                   checkPair ("2^(32*" ^ sn ^ ") x ones") (bitAt n, IntInf.~ (ones n));
                   checkPair ("2^(32*" ^ sn ^ ") x 2^(32*" ^ sn ^ ")") (bitAt n, bitAt n);
                   checkPair ("2^(32*" ^ sn ^ ") x random") (IntInf.~ (bitAt n), randLimbs 40);
                   checkPair ("edge limbs " ^ sn) (signed (edgeLimbs n), signed (edgeLimbs n))
                 end) sizes
      val () = checkPair "ones 32 x ones 300" (ones 32, ones 300)
      (* toString and pow on the same sizes *)
      val () = List.app (fn n =>
                 let
                   val a = signed (randLimbs n)
                   val sn = Int.toString n
                 in
                   Harness.checkString ("toString " ^ sn ^ " limbs") (s a, B.toString (toB a));
                   Harness.checkString ("toString ones " ^ sn) (s (ones n), B.toString (toB (ones n)));
                   Harness.checkString ("toString 2^(32*" ^ sn ^ ")") (s (bitAt n), B.toString (toB (bitAt n)));
                   Harness.checkString ("hex " ^ sn ^ " limbs")
                     (IntInf.fmt StringCvt.HEX a, B.fmt StringCvt.HEX (toB a))
                 end) sizes
      val () = List.app (fn (n, e) =>
                 let val a = signed (randLimbs n)
                 in
                   Harness.checkString ("pow " ^ Int.toString n ^ " limbs ^ " ^ Int.toString e)
                     (s (IntInf.pow (a, e)), B.toString (B.pow (toB a, B.fromInt e)))
                 end)
                 [(32, 2), (33, 3), (64, 2), (65, 5), (129, 3), (300, 2), (3, 100), (1, 1000)]
      val () = Harness.checkString "pow 2^(32*32) squared"
                 (s (bitAt 64), B.toString (B.pow (toB (bitAt 32), B.fromInt 2)))
      val () = Harness.checkString "pow (2^1024 - 1)^3"
                 (s (IntInf.pow (ones 32, 3)), B.toString (B.powInt (toB (ones 32), 3)))
    in () end

  (* ---- division: Knuth Algorithm D ---- *)
  fun division () =
    let
      val () = Harness.section "division (Knuth D) vs IntInf"
      fun checkDiv label (a, b) =
        let val ba = toB a and bb = toB b
        in
          Harness.checkString (label ^ " divMod")
            (pairStrI (IntInf.divMod (a, b)), pairStr (B.divMod (ba, bb)));
          Harness.checkString (label ^ " quotRem")
            (pairStrI (IntInf.quotRem (a, b)), pairStr (B.quotRem (ba, bb)))
        end
      fun hex x = valOf (StringCvt.scanString (IntInf.scan StringCvt.HEX) x)
      (* Operands that need the add-back step D6 and a first estimate of
         base - 1 or more; the first two are the 32-bit forms of the cases in
         Warren, Hacker's Delight, section 9-2, the rest follow Knuth's
         exercise 4.3.1-22 pattern of a dividend just below divisor * base. *)
      val addBack =
        [ ("800000000000000000000003", "200000000000000000000001")
        , ("80000000fffffffe00000000", "80000000ffffffff")
        , ("800000000000000000000000", "8000000000000001")
        , ("7fffffff800000000000000000000000", "800000000000000000000001")
        , ("fffffffffffffffffffffffe00000000", "ffffffffffffffffffffffff")
        , ("7fffffffffffffff8000000000000000", "8000000000000000ffffffff")
        , ("100000000000000000000000000000000", "ffffffff00000001")
        , ("ffffffffffffffff0000000000000000", "ffffffff00000000ffffffff")
        , ("8000000000000000fffffffe0000000000000000", "8000000000000000ffffffff")
        , ("4000000000000000000000000000000000000000", "400000000000000000000001") ]
      val () = List.app (fn (a, b) =>
                 ( checkDiv ("add-back 0x" ^ a ^ " / 0x" ^ b) (hex a, hex b)
                 ; checkDiv ("add-back ~0x" ^ a ^ " / 0x" ^ b) (IntInf.~ (hex a), hex b) ))
                 addBack
      (* dividends of 2-80 limbs over divisors of 1-40 limbs *)
      fun sweep (label, gen, count) =
        let
          fun one k =
            if k > count then ()
            else
              let
                val lb = 1 + randBelow 40
                val la = 2 + randBelow 79
                val a = signed (gen la) and b = signed (gen lb)
              in
                checkDiv (label ^ " #" ^ Int.toString k ^ " (" ^ Int.toString la ^ "/"
                          ^ Int.toString lb ^ " limbs)") (a, b);
                one (k + 1)
              end
        in one 1 end
      val () = sweep ("random", randLimbs, 60)
      val () = sweep ("edge", edgeLimbs, 120)
      (* every divisor length against a dividend one limb longer and equal *)
      val () = List.app (fn n =>
                 let val b = edgeLimbs n
                 in
                   checkDiv ("n+1 by n, n=" ^ Int.toString n) (edgeLimbs (n + 1), b);
                   checkDiv ("n by n, n=" ^ Int.toString n) (edgeLimbs n, b);
                   checkDiv ("exact multiple, n=" ^ Int.toString n) (b * randLimbs 3, b);
                   checkDiv ("multiple - 1, n=" ^ Int.toString n) (b * randLimbs 3 - 1, b)
                 end)
                 [1, 2, 3, 4, 5, 8, 16, 31, 32, 33, 40]
      (* one-limb divisors, including the extremes *)
      val () = List.app (fn d =>
                 checkDiv ("single limb " ^ s d) (signed (edgeLimbs 20), d))
                 [1, 2, 3, 10, 65535, 65536, limbHigh - 1, limbHigh, limbMax - 1, limbMax,
                  IntInf.~ 1, IntInf.~ limbMax]
      val () = Harness.check "divMod by zero raises Div"
                 (raisesDiv (fn () => B.divMod (B.fromInt 7, B.zero)))
      val () = Harness.check "quotRem by zero raises Div"
                 (raisesDiv (fn () => B.quotRem (toB (randLimbs 5), B.zero)))
      val () = Harness.check "0 / 0 raises Div" (raisesDiv (fn () => B.divMod (B.zero, B.zero)))
      val () = Harness.check "div by zero raises Div" (raisesDiv (fn () => B.div (B.one, B.zero)))
      val () = Harness.check "mod by zero raises Div" (raisesDiv (fn () => B.mod (B.one, B.zero)))
      val () = Harness.check "quot by zero raises Div" (raisesDiv (fn () => B.quot (B.one, B.zero)))
      val () = Harness.check "rem by zero raises Div" (raisesDiv (fn () => B.rem (B.one, B.zero)))
    in () end

  (* ---- radix conversion, fmt, scan, IntInf interop ---- *)
  fun textInterop () =
    let
      val () = Harness.section "radix text, fmt/scan and IntInf interop"
      val samples =
        [0, 1, ~1, 9, 10, 35, 36, 37, 255, ~255, 999999999, 1000000000, 1000000001,
         limbMax, two32, two32 + 1, IntInf.~ two32, IntInf.pow (10, 18) - 1,
         IntInf.pow (10, 18), IntInf.pow (10, 27), IntInf.pow (36, 12) - 1,
         IntInf.pow (2, 64) - 1, IntInf.pow (2, 64)]
        @ List.tabulate (12, fn i => signed (randLimbs (1 + 3 * i)))
      (* digit-at-a-time reference rendering *)
      fun refRadix (r : int) (x : IntInf.int) =
        let
          val rr = IntInf.fromInt r
          fun dig d = String.str (String.sub ("0123456789abcdefghijklmnopqrstuvwxyz", IntInf.toInt d))
          fun loop (x, acc) =
            if x = 0 then acc else loop (IntInf.quot (x, rr), dig (IntInf.rem (x, rr)) ^ acc)
        in
          if x = 0 then "0"
          else if x < 0 then "~" ^ loop (IntInf.~ x, "")
          else loop (x, "")
        end
      fun radixRow r =
        let
          val sr = Int.toString r
          val strs = List.map (refRadix r) samples
          val ours = List.map (fn x => B.toStringBase r (toB x)) samples
          val viaBig = List.map (fn x => B.toStringRadix (B.fromInt r) (toB x)) samples
          val back = List.map (fn t => B.toString (valOf (B.fromStringRadix r t))) strs
          val backUpper = List.map (fn t => B.toString (valOf (B.fromStringRadix r (String.map Char.toUpper t)))) strs
          val dec = List.map s samples
        in
          Harness.checkStringList ("toStringBase radix " ^ sr) (strs, ours);
          Harness.checkStringList ("toStringRadix radix " ^ sr) (strs, viaBig);
          Harness.checkStringList ("fromStringRadix radix " ^ sr) (dec, back);
          Harness.checkStringList ("fromStringRadix upper-case radix " ^ sr) (dec, backUpper)
        end
      val () = List.app radixRow (List.tabulate (35, fn i => i + 2))
      (* digits at and around the chunk boundary, with leading zeros *)
      val () = List.app (fn n =>
                 let
                   val digits = String.implode (List.tabulate (n, fn i =>
                                  Char.chr (Char.ord #"0" + (i * 7 + 3) mod 10)))
                   val expect = s (valOf (IntInf.fromString digits))
                 in
                   Harness.checkString ("fromString " ^ Int.toString n ^ " digits")
                     (expect, B.toString (fromS digits));
                   Harness.checkString ("fromString 000 + " ^ Int.toString n ^ " digits")
                     (expect, B.toString (fromS ("000" ^ digits)));
                   Harness.checkString ("fromString ~ + " ^ Int.toString n ^ " digits")
                     (s (IntInf.~ (valOf (IntInf.fromString digits))), B.toString (fromS ("~" ^ digits)))
                 end)
                 [1, 8, 9, 10, 17, 18, 19, 27, 28, 100, 1000]
      val () = List.app (fn e =>
                 Harness.checkString ("toString 10^" ^ Int.toString e)
                   (s (IntInf.pow (10, e)), B.toString (B.powInt (B.fromInt 10, e))))
                 [8, 9, 10, 17, 18, 19, 27, 36, 90, 500]
      val () =
        let
          val v = B.sub (B.powInt (B.fromInt 10, 3000), B.one)       (* 10^3000 - 1 *)
          val text = B.toString v
          val nines = CharVector.tabulate (3000, fn _ => #"9")
        in
          (* every digit, not just the length; then back through the parser,
             and through IntInf's own printer and parser *)
          Harness.check "3000-digit round trip"
            (text = nines
             andalso B.fromString text = SOME v
             andalso B.fromString nines = SOME v
             andalso s (IntInf.pow (10, 3000) - 1) = text
             andalso B.toLarge v = valOf (IntInf.fromString nines));
          Harness.check "3000-digit round trip, mixed digits"
            (let
               val digits = CharVector.tabulate (3000, fn i =>
                              Char.chr (Char.ord #"0" + (if i = 0 then 7 else Int.mod (i * 7 + Int.div (i, 9), 10))))
               val w = fromS digits
             in
               B.toString w = digits
               andalso B.toString (B.~ w) = "~" ^ digits
               andalso s (valOf (IntInf.fromString digits)) = digits
               andalso B.toLarge w = valOf (IntInf.fromString digits)
               andalso B.fromString (B.toString (B.mul (w, w))) = SOME (B.mul (w, w))
             end)
        end
      (* rejected input *)
      val () = List.app (fn (r, t) =>
                 Harness.check ("fromStringRadix " ^ Int.toString r ^ " \"" ^ t ^ "\" -> NONE")
                   (not (isSome (B.fromStringRadix r t))))
                 [(2, ""), (2, "2"), (2, "10102"), (8, "8"), (10, "a"), (10, "1 "), (10, " 1"),
                  (16, "g"), (16, "0x10"), (16, "~"), (16, "+"), (16, "-"), (16, "+-1"),
                  (36, "_"), (36, "z{"), (35, "z"), (11, "b"), (10, "12.5")]
      val () = Harness.checkString "fromStringRadix 16 +ff" ("255", B.toString (valOf (B.fromStringRadix 16 "+ff")))
      val () = Harness.checkString "fromStringRadix 16 -FF" ("~255", B.toString (valOf (B.fromStringRadix 16 "-FF")))
      val () = Harness.checkString "fromStringRadix 36 Zz" ("1295", B.toString (valOf (B.fromStringRadix 36 "Zz")))
      val () = Harness.checkString "fromStringRadix 2 ~0 normalizes" ("0", B.toString (valOf (B.fromStringRadix 2 "~0")))
      val () = List.app (fn r =>
                 ( Harness.check ("toStringBase radix " ^ Int.toString r ^ " raises Domain")
                     (raisesDomain (fn () => B.toStringBase r B.one))
                 ; Harness.check ("toStringRadix radix " ^ Int.toString r ^ " raises Domain")
                     (raisesDomain (fn () => B.toStringRadix (B.fromInt r) B.one))
                 ; Harness.check ("fromStringRadix radix " ^ Int.toString r ^ " raises Domain")
                     (raisesDomain (fn () => B.fromStringRadix r "1")) ))
                 [~1, 0, 1, 37, 100]
      val () = Harness.check "toStringRadix with a radix beyond Int raises Domain"
                 (raisesDomain (fn () => B.toStringRadix (toB (IntInf.pow (2, 80))) B.one))
      (* fmt and scan in the four StringCvt radices *)
      val radices = [("BIN", StringCvt.BIN), ("OCT", StringCvt.OCT),
                     ("DEC", StringCvt.DEC), ("HEX", StringCvt.HEX)]
      fun scanI r t = Option.map s (StringCvt.scanString (IntInf.scan r) t)
      fun scanB r t = Option.map B.toString (StringCvt.scanString (B.scan r) t)
      fun optStr NONE = "NONE" | optStr (SOME t) = "SOME " ^ t
      val () = List.app (fn (name, r) =>
                 let
                   val expect = List.map (IntInf.fmt r) samples
                   val lower = List.map (String.map Char.toLower) expect
                 in
                   Harness.checkStringList ("fmt " ^ name) (expect, List.map (fn x => B.fmt r (toB x)) samples);
                   Harness.checkStringList ("scan " ^ name ^ " of IntInf.fmt")
                     (List.map (optStr o scanI r) expect, List.map (optStr o scanB r) expect);
                   Harness.checkStringList ("scan " ^ name ^ " lower case")
                     (List.map (fn x => "SOME " ^ s x) samples, List.map (optStr o scanB r) lower);
                   Harness.checkStringList ("scan " ^ name ^ " with leading whitespace")
                     (List.map (fn x => "SOME " ^ s x) samples,
                      List.map (fn t => optStr (scanB r (" \t\n" ^ t))) expect)
                 end) radices
      (* what scan consumes and what it leaves *)
      fun scanRest r t =
        case B.scan r Substring.getc (Substring.full t) of
            NONE => "NONE"
          | SOME (v, rest) => B.toString v ^ "|" ^ Substring.string rest
      val () = List.app (fn (name, r, t, expect) =>
                 Harness.checkString ("scan " ^ name ^ " \"" ^ String.toString t ^ "\"")
                   (expect, scanRest r t))
                 [ ("DEC", StringCvt.DEC, "123abc", "123|abc")
                 , ("DEC", StringCvt.DEC, "  -12 34", "~12| 34")
                 , ("DEC", StringCvt.DEC, "+7", "7|")
                 , ("DEC", StringCvt.DEC, "~0", "0|")
                 , ("DEC", StringCvt.DEC, "", "NONE")
                 , ("DEC", StringCvt.DEC, "   ", "NONE")
                 , ("DEC", StringCvt.DEC, "+", "NONE")
                 , ("DEC", StringCvt.DEC, "~ 1", "NONE")
                 , ("DEC", StringCvt.DEC, "x1", "NONE")
                 , ("DEC", StringCvt.DEC, "0x10", "0|x10")
                 , ("DEC", StringCvt.DEC, "12345678901234567890123.5", "12345678901234567890123|.5")
                 , ("BIN", StringCvt.BIN, "10102", "10|2")
                 , ("BIN", StringCvt.BIN, "2", "NONE")
                 , ("OCT", StringCvt.OCT, "~7778", "~511|8")
                 , ("HEX", StringCvt.HEX, "0x1F", "31|")
                 , ("HEX", StringCvt.HEX, "0X1f", "31|")
                 , ("HEX", StringCvt.HEX, "~0xff zz", "~255| zz")
                 , ("HEX", StringCvt.HEX, "-0XFFg", "~255|g")
                 , ("HEX", StringCvt.HEX, "0x", "0|x")
                 , ("HEX", StringCvt.HEX, "0xg", "0|xg")
                 , ("HEX", StringCvt.HEX, "0", "0|")
                 , ("HEX", StringCvt.HEX, "x10", "NONE")
                 , ("HEX", StringCvt.HEX, "00x10", "0|x10")
                 , ("HEX", StringCvt.HEX, "deadBEEFcafe0123456789", "269202023516260331422050185|") ]
      (* toLarge / fromLarge *)
      val () = Harness.checkStringList "toLarge"
                 (List.map s samples, List.map (fn x => s (B.toLarge (toB x))) samples)
      val () = Harness.checkStringList "fromLarge"
                 (List.map s samples, List.map (fn x => B.toString (B.fromLarge x)) samples)
      val () = Harness.check "fromLarge agrees with fromString structurally"
                 (List.all (fn x => B.fromLarge x = toB x) samples)
      val big = signed (randLimbs 300)
      val () = Harness.check "toLarge o fromLarge on 300 limbs" (B.toLarge (B.fromLarge big) = big)
      (* log2, signum, powInt *)
      val () = Harness.checkIntList "log2"
                 ([0, 1, 1, 2, 31, 32, 63, 64, 1000],
                  List.map (fn x => B.log2 (toB x))
                    [1, 2, 3, 4, limbMax, two32, IntInf.pow (2, 64) - 1, IntInf.pow (2, 64),
                     IntInf.pow (2, 1000)])
      val () = Harness.checkIntList "log2 agrees with IntInf.log2"
                 (List.map (fn x => IntInf.log2 (IntInf.abs x + 1)) samples,
                  List.map (fn x => B.log2 (toB (IntInf.abs x + 1))) samples)
      val () = Harness.check "log2 0 raises Domain" (raisesDomain (fn () => B.log2 B.zero))
      val () = Harness.check "log2 ~8 raises Domain" (raisesDomain (fn () => B.log2 (B.fromInt ~8)))
      val () = Harness.checkIntList "signum"
                 (List.map IntInf.sign samples, List.map (fn x => B.signum (toB x)) samples)
      val () = Harness.checkStringList "sign (bignum result)"
                 (List.map (Int.toString o IntInf.sign) samples,
                  List.map (fn x => B.toString (B.sign (toB x))) samples)
      val () = List.app (fn (b, e) =>
                 Harness.checkString ("powInt " ^ s b ^ " ^ " ^ Int.toString e)
                   (s (IntInf.pow (b, e)), B.toString (B.powInt (toB b, e))))
                 [(0, 0), (0, 5), (1, 1000), (~1, 1001), (2, 0), (2, 1), (2, 31), (2, 32),
                  (~2, 33), (3, 200), (~7, 77), (two32, 9), (IntInf.pow (10, 30) + 1, 12)]
      val () = Harness.check "powInt negative exponent raises Domain"
                 (raisesDomain (fn () => B.powInt (B.fromInt 2, ~1)))
      val () = Harness.check "pow negative exponent raises Domain"
                 (raisesDomain (fn () => B.pow (B.fromInt 2, B.fromInt ~1)))
      val () = Harness.check "pow and powInt agree"
                 (B.pow (B.fromInt ~3, B.fromInt 301) = B.powInt (B.fromInt ~3, 301))
    in () end

  (* ---- modpow: Montgomery path (odd moduli) and division path (even) ---- *)
  fun modpowBig () =
    let
      val () = Harness.section "modpow on 256..2048-bit moduli vs IntInf"
      fun modpowI (b : IntInf.int, e : IntInf.int, m : IntInf.int) : IntInf.int =
        let
          fun loop (b, e, acc) =
            if e = 0 then acc
            else loop (IntInf.mod (b * b, m), IntInf.div (e, 2),
                       if IntInf.mod (e, 2) = 1 then IntInf.mod (acc * b, m) else acc)
        in
          loop (IntInf.mod (b, m), e, IntInf.mod (1, m))
        end
      fun check label (b, e, m) =
        Harness.checkString label
          (s (modpowI (b, e, m)), B.toString (B.modpow (toB b, toB e, toB m)))
      fun odd x = if IntInf.mod (x, 2) = 0 then x + 1 else x
      fun even x = if IntInf.mod (x, 2) = 0 then x else x + 1
      fun family (bits, eLimbs, count) =
        let
          val n = bits div 32
          val sb = Int.toString bits
          fun one k =
            if k > count then ()
            else
              let val sk = " #" ^ Int.toString k
              in
                check (sb ^ "-bit odd modulus" ^ sk)
                  (signed (randLimbs (n + 1)), randLimbs eLimbs, odd (randLimbs n));
                check (sb ^ "-bit even modulus" ^ sk)
                  (signed (randLimbs n), randLimbs (Int.min (eLimbs, 8)), even (randLimbs n));
                one (k + 1)
              end
        in one 1 end
      val () = family (256, 8, 6)
      val () = family (1024, 32, 2)
      val () = family (2048, 64, 1)
      val () = check "2048-bit odd modulus, edge limbs" (edgeLimbs 64, edgeLimbs 6, odd (edgeLimbs 64))
      (* the ladder (short exponent) and the 4-bit window (long exponent) *)
      val m = odd (randLimbs 9)
      val b = randLimbs 9
      val () = List.app (fn e => check ("exponent " ^ s e) (b, e, m))
                 [0, 1, 2, 3, 15, 16, 17, 255, 256, 65537, IntInf.pow (2, 63),
                  IntInf.pow (2, 64) - 1, IntInf.pow (2, 64), IntInf.pow (2, 64) + 1,
                  IntInf.pow (2, 65) - 1, IntInf.pow (16, 20), IntInf.pow (16, 20) - 1,
                  IntInf.pow (2, 200) + 1]
      (* moduli with extreme limbs: n' = 1, n' = 2^32 - 1, all ones *)
      val () = List.app (fn (label, m) =>
                 ( check ("modulus " ^ label ^ ", random base") (randLimbs 12, randLimbs 5, m)
                 ; check ("modulus " ^ label ^ ", base m - 1") (m - 1, randLimbs 3, m)
                 ; check ("modulus " ^ label ^ ", base m + 1") (m + 1, randLimbs 3, m) ))
                 [ ("2^32 - 1", limbMax), ("2^32 + 1", two32 + 1), ("3", 3), ("2^64 - 1", IntInf.pow (2, 64) - 1)
                 , ("2^320 - 1", IntInf.pow (2, 320) - 1), ("2^320 + 1", IntInf.pow (2, 320) + 1)
                 , ("2^255 - 19", IntInf.pow (2, 255) - 19)
                 , ("2^256 - 2^224 + 2^192 + 2^96 - 1",
                    IntInf.pow (2, 256) - IntInf.pow (2, 224) + IntInf.pow (2, 192) + IntInf.pow (2, 96) - 1)
                 , ("2^521 - 1", IntInf.pow (2, 521) - 1), ("2^64", IntInf.pow (2, 64))
                 , ("2^320", IntInf.pow (2, 320)), ("10^40", IntInf.pow (10, 40)) ]
      (* small cases and the documented edges *)
      val () = List.app (fn (b, e, m) =>
                 check ("modpow (" ^ s b ^ ", " ^ s e ^ ", " ^ s m ^ ")") (b, e, m))
                 [(0, 0, 7), (0, 5, 7), (5, 0, 7), (7, 3, 7), (14, 3, 7), (~1, 3, 7), (~1, 4, 7),
                  (~10, 3, 6), (10, 3, 6), (6, 100, 6), (3, 5, 2), (4, 5, 2), (123, 456, 1),
                  (0, 0, 1), (2, 10, 1025), (2, 10, 1024), (2, 10, 1023)]
      val () = Harness.checkString "modpow e = 0, m = 1" ("0", B.toString (B.modpow (B.fromInt 9, B.zero, B.one)))
      val () = Harness.checkString "modpow e = 0, m = 2" ("1", B.toString (B.modpow (B.fromInt 9, B.zero, B.fromInt 2)))
      (* a base above m must give what its residue gives *)
      val m2 = odd (randLimbs 8)
      val big = randLimbs 20
      val e2 = randLimbs 4
      val () = Harness.check "modpow reduces a base above m"
                 (B.modpow (toB big, toB e2, toB m2) = B.modpow (toB (IntInf.mod (big, m2)), toB e2, toB m2)
                  andalso IntInf.mod (big, m2) <> big)
      val () = Harness.check "modpow reduces a negative base"
                 (B.modpow (toB (IntInf.~ big), toB e2, toB m2)
                  = B.modpow (toB (IntInf.mod (IntInf.~ big, m2)), toB e2, toB m2))
      (* Fermat: a^(p-1) = 1 mod p for the NIST P-256 and Curve25519 primes *)
      val p25519 = IntInf.pow (2, 255) - 19
      val () = Harness.checkString "Fermat on 2^255 - 19"
                 ("1", B.toString (B.modpow (toB (randLimbs 7), toB (p25519 - 1), toB p25519)))
      val () = Harness.check "modpow m = 0 raises Div"
                 (raisesDiv (fn () => B.modpow (B.fromInt 2, B.fromInt 3, B.zero)))
      val () = Harness.check "modpow m < 0 raises Div"
                 (raisesDiv (fn () => B.modpow (B.fromInt 2, B.fromInt 3, B.fromInt ~7)))
      val () = Harness.check "modpow e < 0 raises Domain"
                 (raisesDomain (fn () => B.modpow (B.fromInt 2, B.fromInt ~1, B.fromInt 7)))
      val () = Harness.check "modpow e < 0 and m = 0 raises Domain"
                 (raisesDomain (fn () => B.modpow (B.fromInt 2, B.fromInt ~1, B.zero)))
    in () end

  (* ---- Basis INTEGER parity ---- *)
  fun integerParity () =
    let
      val () = Harness.section "INTEGER-style conveniences vs IntInf"
      val () = Harness.checkString "zero" ("0", B.toString B.zero)
      val () = Harness.checkString "one" ("1", B.toString B.one)
      val () = Harness.check "zero = fromInt 0" (B.zero = B.fromInt 0)
      val () = Harness.check "one = fromInt 1" (B.one = B.fromInt 1)
      val () = Harness.check "~ zero = zero" (B.~ B.zero = B.zero)
      val () = Harness.check "x - x = zero" (let val x = toB (randLimbs 9) in B.sub (x, x) = B.zero end)
      val () = Harness.check "one <> zero" (B.one <> B.zero)
      val () = Harness.check "equality is structural after arithmetic"
                 (B.add (toB (two32 - 1), B.one) = B.shl (B.one, 32)
                  andalso B.sub (toB two32, toB two32) = B.fromBytes (ofInts [0, 0, 0])
                  andalso valOf (B.fromString "000123") = B.fromInt 123
                  andalso valOf (B.fromString "~0") = B.zero)
      fun b2s true = "t" | b2s false = "f"
      fun one k =
        let
          val a = if k mod 7 = 0 then 0 else randVal ()
          val b = if k mod 5 = 0 then a else if k mod 11 = 0 then IntInf.~ a else randVal ()
          val ba = toB a and bb = toB b
          val si = " #" ^ Int.toString k
          val () = Harness.checkString ("< <= > >= =" ^ si)
                     (b2s (a < b) ^ b2s (a <= b) ^ b2s (a > b) ^ b2s (a >= b) ^ b2s (a = b),
                      b2s (B.< (ba, bb)) ^ b2s (B.<= (ba, bb)) ^ b2s (B.> (ba, bb))
                      ^ b2s (B.>= (ba, bb)) ^ b2s (ba = bb))
          val () = Harness.checkString ("min max" ^ si)
                     (pairStrI (IntInf.min (a, b), IntInf.max (a, b)),
                      pairStr (B.min (ba, bb), B.max (ba, bb)))
          val () = Harness.checkString ("isZero isEven isOdd sameSign" ^ si)
                     (b2s (a = 0) ^ b2s (IntInf.mod (a, 2) = 0) ^ b2s (IntInf.mod (a, 2) = 1)
                      ^ b2s (IntInf.sameSign (a, b)),
                      b2s (B.isZero ba) ^ b2s (B.isEven ba) ^ b2s (B.isOdd ba)
                      ^ b2s (B.sameSign (ba, bb)))
          val d = if b = 0 then 3 else b
          val bd = toB d
          val () = Harness.checkString ("div mod quot rem" ^ si)
                     (String.concatWith " " (List.map s
                        [IntInf.div (a, d), IntInf.mod (a, d), IntInf.quot (a, d), IntInf.rem (a, d)]),
                      String.concatWith " " (List.map B.toString
                        [B.div (ba, bd), B.mod (ba, bd), B.quot (ba, bd), B.rem (ba, bd)]))
          val () = Harness.checkString ("infix + - *" ^ si)
                     (String.concatWith " " (List.map s [a + b, a - b, a * b]),
                      String.concatWith " " (List.map B.toString
                        [B.+ (ba, bb), B.- (ba, bb), B.* (ba, bb)]))
        in () end
      fun loop k = if k > 40 then () else (one k; loop (k + 1))
      val () = loop 1
      (* small operands, every sign pattern of floored and truncated division *)
      val () = List.app (fn (a, d) =>
                 Harness.checkString ("div mod quot rem " ^ s a ^ " by " ^ s d)
                   (String.concatWith " " (List.map s
                      [IntInf.div (a, d), IntInf.mod (a, d), IntInf.quot (a, d), IntInf.rem (a, d)]),
                    String.concatWith " " (List.map B.toString
                      [B.div (toB a, toB d), B.mod (toB a, toB d),
                       B.quot (toB a, toB d), B.rem (toB a, toB d)])))
                 [(7, 2), (~7, 2), (7, ~2), (~7, ~2), (6, 3), (~6, 3), (6, ~3), (~6, ~3),
                  (0, 5), (0, ~5), (1, 5), (~1, 5), (1, ~5), (~1, ~5)]
    in () end

  (* ---- extGcd, modInverse, lcm, isSquare, jacobi, isPrime, nextPrime ---- *)
  fun numberTheory () =
    let
      val () = Harness.section "number-theory primitives"
      fun extCheck label (a, b) =
        let
          val ba = toB a and bb = toB b
          val (g, x, y) = B.extGcd (ba, bb)
        in
          Harness.checkString (label ^ " extGcd g") (s (gcdI (a, b)), B.toString g);
          Harness.check (label ^ " extGcd a*x + b*y = g")
            (B.add (B.mul (ba, x), B.mul (bb, y)) = g)
        end
      val () = List.app (fn (a, b) => extCheck ("(" ^ s a ^ ", " ^ s b ^ ")") (a, b))
                 [(0, 0), (0, 5), (5, 0), (0, ~5), (~5, 0), (1, 1), (240, 46), (~240, 46),
                  (240, ~46), (~240, ~46), (46, 240), (17, 17), (17, ~17), (1, 0), (~1, 0),
                  (two32, limbMax), (IntInf.pow (2, 100), IntInf.pow (6, 40))]
      val () = Harness.checkString "extGcd (240, 46) coefficients"
                 ("2 ~9 47", let val (g, x, y) = B.extGcd (B.fromInt 240, B.fromInt 46)
                             in String.concatWith " " (List.map B.toString [g, x, y]) end)
      fun loopExt k =
        if k > 25 then ()
        else ( extCheck ("random #" ^ Int.toString k)
                 (signed (randLimbs (1 + randBelow 12)), signed (randLimbs (1 + randBelow 12)))
             ; loopExt (k + 1) )
      val () = loopExt 1
      val () = extCheck "40 x 40 limbs with a common factor"
                 (randLimbs 30 * randLimbs 10, randLimbs 30 * randLimbs 10)
      (* modInverse *)
      fun invStr NONE = "NONE" | invStr (SOME x) = B.toString x
      val () = List.app (fn (a, m, expect) =>
                 Harness.checkString ("modInverse (" ^ s a ^ ", " ^ s m ^ ")")
                   (expect, invStr (B.modInverse (toB a, toB m))))
                 [(3, 7, "5"), (~3, 7, "2"), (10, 7, "5"), (1, 7, "1"), (6, 7, "6"), (0, 7, "NONE"),
                  (7, 7, "NONE"), (14, 7, "NONE"), (2, 4, "NONE"), (3, 4, "3"), (0, 1, "0"),
                  (5, 1, "0"), (~5, 1, "0"), (1, 2, "1"), (17, 3120, "2753"), (65537, 3120, "2753"),
                  (3, 1000000007, "333333336")]
      val () = Harness.check "modInverse m = 0 raises Div"
                 (raisesDiv (fn () => B.modInverse (B.fromInt 3, B.zero)))
      val () = Harness.check "modInverse m < 0 raises Div"
                 (raisesDiv (fn () => B.modInverse (B.fromInt 3, B.fromInt ~7)))
      fun loopInv k =
        if k > 25 then ()
        else
          let
            val m = randLimbs (1 + randBelow 10) + 1
            val a = signed (randLimbs (1 + randBelow 12))
            val bm = toB m and ba = toB a
            val coprime = gcdI (a, m) = 1
            val ok =
              case B.modInverse (ba, bm) of
                  NONE => not coprime
                | SOME x => coprime andalso B.signum x >= 0 andalso B.< (x, bm)
                            andalso B.mod (B.mul (ba, x), bm) = B.mod (B.one, bm)
          in
            Harness.check ("modInverse random #" ^ Int.toString k) ok; loopInv (k + 1)
          end
      val () = loopInv 1
      val p256 = IntInf.pow (2, 256) - IntInf.pow (2, 224) + IntInf.pow (2, 192) + IntInf.pow (2, 96) - 1
      val a256 = randLimbs 8
      val () = Harness.check "modInverse agrees with Fermat inversion mod the P-256 prime"
                 (B.modInverse (toB a256, toB p256)
                  = SOME (B.modpow (toB a256, toB (p256 - 2), toB p256)))
      (* lcm *)
      val () = List.app (fn (a, b, expect) =>
                 Harness.checkString ("lcm (" ^ s a ^ ", " ^ s b ^ ")")
                   (expect, B.toString (B.lcm (toB a, toB b))))
                 [(0, 0, "0"), (0, 5, "0"), (5, 0, "0"), (4, 6, "12"), (~4, 6, "12"), (4, ~6, "12"),
                  (~4, ~6, "12"), (1, 1, "1"), (7, 7, "7"), (21, 6, "42"),
                  (two32, limbMax, "18446744069414584320")]
      val () = let val a = randLimbs 20 and b = randLimbs 15 and c = randLimbs 4
               in Harness.checkString "lcm of 24- and 19-limb multiples"
                    (s (IntInf.quot (a * c * b * c, gcdI (a * c, b * c))),
                     B.toString (B.lcm (toB (a * c), toB (IntInf.~ (b * c)))))
               end
      (* isSquare *)
      val () = Harness.checkStringList "isSquare 0..40 and negatives"
                 (List.map Int.toString [0, 1, 4, 9, 16, 25, 36],
                  List.map Int.toString
                    (List.filter (fn i => B.isSquare (B.fromInt i)) (List.tabulate (81, fn i => i - 40))))
      val () = List.app (fn n =>
                 let val r = randLimbs n
                     val sn = Int.toString n
                 in
                   Harness.check ("isSquare r^2, " ^ sn ^ " limbs") (B.isSquare (toB (r * r)));
                   Harness.check ("isSquare r^2 + 1, " ^ sn ^ " limbs") (not (B.isSquare (toB (r * r + 1))));
                   Harness.check ("isSquare r^2 - 1, " ^ sn ^ " limbs") (not (B.isSquare (toB (r * r - 1))));
                   Harness.check ("isSquare 16 r^2 + 16, " ^ sn ^ " limbs")
                     (not (B.isSquare (toB (16 * r * r + 16))));
                   Harness.check ("isSquare ~(r^2), " ^ sn ^ " limbs") (not (B.isSquare (toB (IntInf.~ (r * r)))))
                 end) [1, 2, 3, 16, 40]
      (* jacobi against a direct IntInf implementation *)
      fun jacobiI (a : IntInf.int, n : IntInf.int) : int =
        let
          fun loop (a, n, t) =
            if a = 0 then (if n = 1 then t else 0)
            else if IntInf.mod (a, 2) = 0
            then let val r = IntInf.mod (n, 8)
                 in loop (IntInf.div (a, 2), n, if r = 3 orelse r = 5 then ~t else t) end
            else loop (IntInf.mod (n, a), a,
                       if IntInf.mod (a, 4) = 3 andalso IntInf.mod (n, 4) = 3 then ~t else t)
        in loop (IntInf.mod (a, n), n, 1) end
      val () = Harness.checkIntList "jacobi (a/45) for a = 0..44 (first rows of the textbook table)"
                 (List.tabulate (45, fn a => jacobiI (IntInf.fromInt a, 45)),
                  List.tabulate (45, fn a => B.jacobi (B.fromInt a, B.fromInt 45)))
      val () = Harness.checkIntList "jacobi (a/7), Legendre symbols"
                 ([0, 1, 1, ~1, 1, ~1, ~1, 0, 1, ~1],
                  List.map (fn a => B.jacobi (B.fromInt a, B.fromInt 7)) [0, 1, 2, 3, 4, 5, 6, 7, 8, ~1])
      val () = Harness.checkInt "jacobi (1001/9907)" (~1, B.jacobi (B.fromInt 1001, B.fromInt 9907))
      val () = Harness.checkInt "jacobi (19/45)" (1, B.jacobi (B.fromInt 19, B.fromInt 45))
      val () = Harness.checkInt "jacobi (8/21)" (~1, B.jacobi (B.fromInt 8, B.fromInt 21))
      val () = Harness.checkInt "jacobi (5/21)" (1, B.jacobi (B.fromInt 5, B.fromInt 21))
      val () = Harness.checkInt "jacobi (a/1) = 1" (1, B.jacobi (B.fromInt 12345, B.one))
      val () = Harness.checkInt "jacobi (0/1) = 1" (1, B.jacobi (B.zero, B.one))
      fun loopJac k =
        if k > 30 then ()
        else
          let
            val n0 = randLimbs (1 + randBelow 8)
            val n = if IntInf.mod (n0, 2) = 0 then n0 + 1 else n0
            val a = signed (randLimbs (1 + randBelow 10))
          in
            Harness.checkInt ("jacobi random #" ^ Int.toString k)
              (jacobiI (a, n), B.jacobi (toB a, toB n));
            loopJac (k + 1)
          end
      val () = loopJac 1
      val () = List.app (fn n =>
                 Harness.check ("jacobi (3/" ^ s n ^ ") raises Domain")
                   (raisesDomain (fn () => B.jacobi (B.fromInt 3, toB n))))
                 [0, ~1, ~7, 2, 8, two32]
      (* isPrime / nextPrime *)
      fun trialPrime n =
        n >= 2 andalso
        let fun loop d = d * d > n orelse (n mod d <> 0 andalso loop (d + 1)) in loop 2 end
      val upTo = 2000
      val () = Harness.checkIntList "isPrime agrees with trial division below 2000"
                 (List.filter trialPrime (List.tabulate (upTo, fn i => i)),
                  List.filter (fn i => B.isPrime (B.fromInt i)) (List.tabulate (upTo, fn i => i)))
      val () = Harness.check "isPrime is false for negatives"
                 (not (List.exists (fn i => B.isPrime (B.fromInt (~i))) [1, 2, 3, 5, 7, 97]))
      fun nextTrial n = let fun loop c = if trialPrime c then c else loop (c + 1) in loop (n + 1) end
      val () = Harness.checkIntList "nextPrime agrees with trial division, n = ~5..1200"
                 (List.tabulate (1206, fn i => nextTrial (Int.max (i - 5, 1))),
                  List.tabulate (1206, fn i => valOf (B.toInt (B.nextPrime (B.fromInt (i - 5))))))
      val () = List.app (fn (n, expect) =>
                 Harness.checkString ("nextPrime " ^ n) (expect, B.toString (B.nextPrime (fromS n))))
                 [ ("~1000000000000000000000", "2")
                 , ("1000000000", "1000000007")
                 , ("1000000007", "1000000009")
                 , ("1000000000000", "1000000000039")
                 , ("1000000000000000000", "1000000000000000003")
                 , ("18446744073709551616", "18446744073709551629")
                 , ("2305843009213693950", "2305843009213693951")
                 , ("618970019642690137449562110", "618970019642690137449562111")
                 , ("318665857834031151167460", "318665857834031151167483") ]
      (* a prime gap found the slow way: every candidate in between is
         rejected by the full test, and the ends are accepted *)
      val start = toB (randLimbs 8)
      val np = B.nextPrime start
      fun noneBetween c = B.>= (c, np) orelse (not (B.isPrime c) andalso noneBetween (B.add (c, B.one)))
      val () = Harness.check "nextPrime of a 256-bit value: result is prime"
                 (B.isPrime np andalso B.> (np, start))
      val () = Harness.check "nextPrime of a 256-bit value: nothing skipped"
                 (noneBetween (B.add (start, B.one)))
      val () = Harness.check "nextPrime p > p for a prime p"
                 (B.> (B.nextPrime np, np) andalso B.isPrime (B.nextPrime np))
      val () = Harness.check "isPrime rejects the 12-base strong pseudoprime"
                 (not (B.isPrime (fromS "318665857834031151167461")))
      val () = Harness.check "isPrime = isProbablePrime with 12 rounds on Mersenne exponents"
                 (List.map (fn e => B.isPrime (B.sub (B.powInt (B.fromInt 2, e), B.one)))
                           [61, 67, 89, 107, 127, 257, 521]
                  = [true, false, true, true, true, false, true])
    in () end

  (* ---- byte codecs ---- *)
  fun bytesMore () =
    let
      val () = Harness.section "padded, little-endian and signed bytes"
      val () = List.app (fn (n, len, expect) =>
                 Harness.checkIntList ("toBytesPadded (" ^ Int.toString n ^ ", " ^ Int.toString len ^ ")")
                   (expect, toInts (B.toBytesPadded (B.fromInt n, len))))
                 [(0, 0, []), (0, 3, [0, 0, 0]), (1, 1, [1]), (1, 4, [0, 0, 0, 1]),
                  (256, 2, [1, 0]), (256, 5, [0, 0, 0, 1, 0]), (~256, 3, [0, 1, 0]),
                  (65535, 2, [255, 255]), (16777216, 4, [1, 0, 0, 0]), (16777216, 9, [0, 0, 0, 0, 0, 1, 0, 0, 0])]
      val () = List.app (fn (n, len) =>
                 Harness.check ("toBytesPadded (" ^ Int.toString n ^ ", " ^ Int.toString len ^ ") raises Size")
                   (raisesSize (fn () => B.toBytesPadded (B.fromInt n, len))))
                 [(1, 0), (256, 1), (~256, 1), (65536, 2), (16777216, 3), (0, ~1), (5, ~3)]
      val () = List.app (fn (n, expect) =>
                 Harness.checkIntList ("toBytesLE " ^ Int.toString n)
                   (expect, toInts (B.toBytesLE (B.fromInt n))))
                 [(0, []), (1, [1]), (255, [255]), (256, [0, 1]), (~256, [0, 1]),
                  (16777216, [0, 0, 0, 1]), (66051, [3, 2, 1])]
      val () = Harness.checkString "fromBytesLE []" ("0", B.toString (B.fromBytesLE (ofInts [])))
      val () = Harness.checkString "fromBytesLE [0,1]" ("256", B.toString (B.fromBytesLE (ofInts [0, 1])))
      val () = Harness.checkString "fromBytesLE trailing zeros" ("1", B.toString (B.fromBytesLE (ofInts [1, 0, 0, 0, 0, 0])))
      val () = Harness.checkString "fromBytesLE [3,2,1]" ("66051", B.toString (B.fromBytesLE (ofInts [3, 2, 1])))
      (* the DER INTEGER content octets of X.690 8.3 *)
      val signedVectors =
        [ ("0", [0]), ("1", [1]), ("127", [127]), ("128", [0, 128]), ("255", [0, 255]),
          ("256", [1, 0]), ("32767", [127, 255]), ("32768", [0, 128, 0]),
          ("~1", [255]), ("~127", [129]), ("~128", [128]), ("~129", [255, 127]),
          ("~255", [255, 1]), ("~256", [255, 0]), ("~257", [254, 255]),
          ("~32768", [128, 0]), ("~32769", [255, 127, 255]),
          ("4294967295", [0, 255, 255, 255, 255]), ("~4294967295", [255, 0, 0, 0, 1]),
          ("~4294967296", [255, 0, 0, 0, 0]), ("2147483648", [0, 128, 0, 0, 0]),
          ("~2147483648", [128, 0, 0, 0]), ("~2147483649", [255, 127, 255, 255, 255]),
          ("~18446744073709551616", [255, 0, 0, 0, 0, 0, 0, 0, 0]),
          ("~9223372036854775808", [128, 0, 0, 0, 0, 0, 0, 0]) ]
      val () = List.app (fn (n, bytes) =>
                 ( Harness.checkIntList ("toBytesSigned " ^ n) (bytes, toInts (B.toBytesSigned (fromS n)))
                 ; Harness.checkString ("fromBytesSigned of " ^ n) (n, B.toString (B.fromBytesSigned (ofInts bytes))) ))
                 signedVectors
      val () = Harness.checkString "fromBytesSigned []" ("0", B.toString (B.fromBytesSigned (ofInts [])))
      val () = Harness.checkString "fromBytesSigned non-minimal positive" ("1", B.toString (B.fromBytesSigned (ofInts [0, 0, 1])))
      val () = Harness.checkString "fromBytesSigned non-minimal negative" ("~1", B.toString (B.fromBytesSigned (ofInts [255, 255, 255, 255, 255])))
      val () = Harness.checkString "fromBytesSigned [255,255,128]" ("~128", B.toString (B.fromBytesSigned (ofInts [255, 255, 128])))
      (* round trips across limb boundaries *)
      fun refBytes (a : IntInf.int) =      (* big-endian magnitude, one divide per byte *)
        let fun loop (x, acc) = if x = 0 then acc else loop (IntInf.div (x, 256), IntInf.toInt (IntInf.mod (x, 256)) :: acc)
        in loop (IntInf.abs a, []) end
      fun one k =
        if k > 40 then ()
        else
          let
            val nbytes = 1 + randBelow 70
            val a = signed (IntInf.mod (randLimbs 18, IntInf.pow (256, nbytes)))
            val ba = toB a
            val si = " #" ^ Int.toString k
            val be = refBytes a
          in
            Harness.checkIntList ("toBytes vs reference" ^ si) (be, toInts (B.toBytes ba));
            Harness.checkIntList ("toBytesLE vs reference" ^ si) (List.rev be, toInts (B.toBytesLE ba));
            Harness.checkIntList ("toBytesPadded vs reference" ^ si)
              (List.tabulate (80 - List.length be, fn _ => 0) @ be, toInts (B.toBytesPadded (ba, 80)));
            Harness.check ("byte round trips" ^ si)
              (B.fromBytes (B.toBytes ba) = B.abs ba
               andalso B.fromBytesLE (B.toBytesLE ba) = B.abs ba
               andalso B.fromBytes (B.toBytesPadded (ba, 80)) = B.abs ba
               andalso B.fromBytesSigned (B.toBytesSigned ba) = ba
               andalso B.fromBytes (ofInts (0 :: 0 :: be)) = B.abs ba
               andalso B.fromBytesLE (ofInts (List.rev be @ [0, 0, 0, 0, 0])) = B.abs ba);
            Harness.check ("toBytesSigned is minimal" ^ si)
              (let val v = toInts (B.toBytesSigned ba)
               in case v of
                      x :: y :: _ => not (x = 0 andalso y < 128) andalso not (x = 255 andalso y >= 128)
                    | _ => true
               end);
            one (k + 1)
          end
      val () = one 1
      val () = Harness.check "fromBytes of 1..40 bytes of 0xFF is 2^(8n) - 1"
                 (List.all (fn n => B.fromBytes (ofInts (List.tabulate (n, fn _ => 255)))
                                    = B.sub (B.shl (B.one, 8 * n), B.one))
                           (List.tabulate (40, fn i => i + 1)))
      val () = Harness.check "fromBytesSigned of 1..40 bytes of 0xFF is ~1"
                 (List.all (fn n => B.fromBytesSigned (ofInts (List.tabulate (n, fn _ => 255))) = B.fromInt ~1)
                           (List.tabulate (40, fn i => i + 1)))
      val () = Harness.check "toBytesSigned (~(2^(8n))) is 0xFF then n zero bytes"
                 (List.all (fn n => toInts (B.toBytesSigned (B.~ (B.shl (B.one, 8 * n))))
                                    = 255 :: List.tabulate (n, fn _ => 0))
                           (List.tabulate (20, fn i => i + 1)))
      val () = Harness.check "toBytesSigned (~(2^(8n-1))) is 0x80 then n-1 zero bytes"
                 (List.all (fn n => toInts (B.toBytesSigned (B.~ (B.shl (B.one, 8 * n - 1))))
                                    = 128 :: List.tabulate (n - 1, fn _ => 0))
                           (List.tabulate (20, fn i => i + 1)))
    in () end

  (* ---- paths the earlier sections never reach ---- *)
  fun edgePaths () =
    let
      val () = Harness.section "host-integer limits, error paths and negative bit operands"
      (* read through refs so no compiler folds the limits into the call *)
      val maxRef = ref (valOf Int.maxInt)
      val minRef = ref (valOf Int.minInt)
      val maxI = !maxRef and minI = !minRef
      val bMax = B.fromInt maxI and bMin = B.fromInt minI
      val () = Harness.check "fromInt Int.maxInt prints as Int.toString"
                 (B.toString bMax = Int.toString maxI)
      val () = Harness.check "fromInt Int.minInt prints as Int.toString"
                 (B.toString bMin = Int.toString minI)
      val () = Harness.check "toInt (fromInt Int.maxInt)" (B.toInt bMax = SOME maxI)
      val () = Harness.check "toInt (fromInt Int.minInt)" (B.toInt bMin = SOME minI)
      val () = Harness.check "toInt (Int.maxInt + 1) = NONE" (B.toInt (B.add (bMax, B.one)) = NONE)
      val () = Harness.check "toInt (Int.minInt - 1) = NONE" (B.toInt (B.sub (bMin, B.one)) = NONE)
      val () = Harness.check "toInt (Int.maxInt - 1)" (B.toInt (B.sub (bMax, B.one)) = SOME (maxI - 1))
      val () = Harness.check "toInt (Int.minInt + 1)" (B.toInt (B.add (bMin, B.one)) = SOME (minI + 1))
      val () = Harness.check "Int.minInt = ~(Int.maxInt) - 1" (bMin = B.sub (B.~ bMax, B.one))
      val () = Harness.check "toInt (2^200) = NONE" (B.toInt (B.shl (B.one, 200)) = NONE)
      val () = Harness.check "toInt (~(2^200)) = NONE" (B.toInt (B.~ (B.shl (B.one, 200))) = NONE)
      val () = Harness.check "fromInt agrees with fromLarge at the limits"
                 (bMax = B.fromLarge (Int.toLarge maxI) andalso bMin = B.fromLarge (Int.toLarge minI))
      val () = Harness.check "log2 (Int.maxInt) + 2 = bit width of Int"
                 (B.log2 bMax + 2 = valOf Int.precision)
      (* sign *)
      val () = Harness.checkStringList "sign"
                 (["~1", "0", "1", "~1", "1"],
                  List.map (B.toString o B.sign)
                    [B.fromInt ~5, B.zero, B.fromInt 5, B.~ (B.shl (B.one, 99)), B.shl (B.one, 99)])
      (* Domain on negative bit indices and shifts *)
      val x = B.fromInt 5
      val () = List.app (fn (name, f) => Harness.check (name ^ " with a negative index raises Domain") (raisesDomain f))
                 [ ("shl", fn () => ignore (B.shl (x, ~1))), ("shr", fn () => ignore (B.shr (x, ~1)))
                 , ("bit", fn () => ignore (B.bit (x, ~1))), ("testBit", fn () => ignore (B.testBit (x, ~1)))
                 , ("setBit", fn () => ignore (B.setBit (x, ~1))), ("clearBit", fn () => ignore (B.clearBit (x, ~1))) ]
      val () = Harness.check "isqrt ~1 raises Domain" (raisesDomain (fn () => B.isqrt (B.fromInt ~1)))
      val () = Harness.check "nthRoot (0, 5) raises Domain" (raisesDomain (fn () => B.nthRoot (0, x)))
      val () = Harness.check "nthRoot (3, ~8) raises Domain" (raisesDomain (fn () => B.nthRoot (3, B.fromInt ~8)))
      (* bit probes on negative operands, against IntInf *)
      val bitI = testBitI
      fun popI (a : IntInf.int) =
        let fun loop (x, n) = if x = 0 then n else loop (IntInf.div (x, 2), n + IntInf.toInt (IntInf.mod (x, 2)))
        in loop (IntInf.abs a, 0) end
      fun lenI (a : IntInf.int) = if a = 0 then 0 else IntInf.log2 (IntInf.abs a) + 1
      val positions = [0, 1, 2, 31, 32, 33, 63, 64, 65, 95, 96, 127, 128, 200, 300]
      fun one k =
        if k > 25 then ()
        else
          let
            val a = IntInf.~ (if k <= 5 then IntInf.pow (2, 32 * k) else edgeLimbs (1 + randBelow 6))
            val ba = toB a
            val si = " #" ^ Int.toString k
          in
            Harness.check ("bit on a negative operand" ^ si)
              (List.all (fn i => B.bit (ba, i) = bitI (a, i) andalso B.testBit (ba, i) = bitI (a, i)) positions);
            Harness.checkStringList ("setBit on a negative operand" ^ si)
              (List.map (fn i => s (setBitI (a, i))) positions,
               List.map (fn i => B.toString (B.setBit (ba, i))) positions);
            Harness.checkStringList ("clearBit on a negative operand" ^ si)
              (List.map (fn i => s (clearBitI (a, i))) positions,
               List.map (fn i => B.toString (B.clearBit (ba, i))) positions);
            Harness.checkInt ("popcount of a negative operand" ^ si) (popI a, B.popcount ba);
            Harness.checkInt ("bitLength of a negative operand" ^ si) (lenI a, B.bitLength ba);
            one (k + 1)
          end
      val () = one 1
      (* round counts outside 1..12 *)
      val carmichael = B.fromInt 561
      val p = fromS "2305843009213693951"
      val psp2 = B.fromInt 2047                   (* strong pseudoprime to base 2 only *)
      val () = List.app (fn r =>
                 ( Harness.check ("isProbablePrime (2^61 - 1, " ^ s r ^ ")") (B.isProbablePrime (p, toB r))
                 ; Harness.check ("isProbablePrime (561, " ^ s r ^ ") is false") (not (B.isProbablePrime (carmichael, toB r))) ))
                 [~5, 0, 1, 2, 11, 12, 13, 1000, IntInf.pow (2, 100), IntInf.~ (IntInf.pow (2, 100))]
      val () = Harness.check "rounds 0 and 1 run base 2 only: 2047 passes"
                 (B.isProbablePrime (psp2, B.zero) andalso B.isProbablePrime (psp2, B.one)
                  andalso B.isProbablePrime (psp2, B.fromInt ~3))
      val () = Harness.check "rounds 2 and above reject 2047"
                 (not (B.isProbablePrime (psp2, B.fromInt 2))
                  andalso not (B.isProbablePrime (psp2, B.fromInt 13))
                  andalso not (B.isProbablePrime (psp2, toB (IntInf.pow (2, 100)))))
      val () = Harness.check "a round count beyond host Int runs all 12 bases and the Lucas test"
                 (not (B.isProbablePrime (fromS "318665857834031151167461", toB (IntInf.pow (2, 100)))))
      (* the round-trip property, this time against IntInf's own text *)
      fun rt k =
        if k > 40 then true
        else
          let val a = randVal ()
          in B.toString (toB a) = IntInf.toString a
             andalso B.toLarge (valOf (B.fromString (IntInf.toString a))) = a
             andalso rt (k + 1)
          end
      val () = Harness.check "toString/fromString agree with IntInf.toString on 40 values" (rt 1)
    in () end

  (* ======================================================================
     Regression checks for the review of the second feature round.
     ====================================================================== *)

  (* What [open BigInt] does to the host-integer operators: inside the
     [local], [<], [*], [min], [div] and [mod] are the bignum ones, so the
     host integer has to be reached as [Int.<], [Int.-] and so on. *)
  local
    open BigInt
  in
    fun factOpen (n : Int.int) : int =
      if Int.< (n, 2) then one else fromInt n * factOpen (Int.- (n, 1))
    fun openOps (a : int, b : int) : string list =
      [ Bool.toString (a < b), Bool.toString (a <= b), Bool.toString (a > b)
      , Bool.toString (a >= b), toString (min (a, b)), toString (max (a, b))
      , toString (a div b), toString (a mod b), toString (quot (a, b)), toString (rem (a, b)) ]
  end

  fun countFailing f xs = List.foldl (fn (x, n) => if f x then n else n + 1) 0 xs

  (* ---- S1: bit-operation oracles that cannot abort Poly/ML ---- *)
  fun reviewBits () =
    let
      val () = Harness.section "review: bit operations on negatives against an arithmetic oracle"
      val () = Harness.checkStringList "the arithmetic oracle on fixed sign mixes"
                 (["0", "~2", "~2", "~12", "~10", "2", "8", "4", "~6", "~1", "0", "11", "~13"],
                  List.map s [ andI (~12, 10), orI (~12, 10), xorI (~12, 10)
                             , andI (~12, ~10), orI (~12, ~10), xorI (~12, ~10)
                             , andI (12, 10), andI (12, ~10), xorI (12, ~10)
                             , notI 0, notI ~1, notI ~12, notI 12 ])
      val minus2to64 = "~18446744073709551616"
      (* the inputs on which Poly/ML 5.9.2's own IntInf.andb/xorb abort *)
      val () = List.app (fn (a, i) =>
                 Harness.checkString ("clearBit (" ^ a ^ ", " ^ Int.toString i ^ ") carries into a new limb")
                   (minus2to64, B.toString (B.clearBit (fromS a, i))))
                 [ ("~18446744073709551615", 0), ("~9223372036854775808", 63)
                 , ("~18446744069414584320", 32), ("~18446744071562067968", 31)
                 , ("~18446744073709551614", 1), ("~18446744065119617024", 33) ]
      val m = fromS "~18446744073709551615"
      val () = Harness.checkString "xorb (1, ~(2^64 - 1))" (minus2to64, B.toString (B.xorb (B.one, m)))
      val () = Harness.checkString "andb (~(2^64 - 1), notb 1)"
                 (minus2to64, B.toString (B.andb (m, B.notb B.one)))
      val () = Harness.checkString "orb (~(2^64 - 1), 1) is unchanged"
                 ("~18446744073709551615", B.toString (B.orb (m, B.one)))
      val () = Harness.check "clearBit (~(2^(32k) - 1), 0) = ~(2^(32k)) for k = 1..12"
                 (List.all (fn k =>
                    B.clearBit (B.~ (B.sub (B.shl (B.one, 32 * k), B.one)), 0) = B.~ (B.shl (B.one, 32 * k)))
                    (List.tabulate (12, fn i => i + 1)))
      (* every two-limb value made of boundary limbs, negated: the set the
         review ran through the old oracle, where 6 of the 30 aborted *)
      val edge = [0, 1, limbHigh - 1, limbHigh, limbMax, limbMax - 1]
      val twoLimb = List.concat (List.map (fn hi =>
                      if hi = 0 then [] else List.map (fn lo => IntInf.~ (hi * two32 + lo)) edge) edge)
      val positions = [0, 1, 2, 30, 31, 32, 33, 62, 63, 64, 65, 95, 96, 127, 128]
      val () = Harness.checkInt "number of two-limb boundary values" (30, List.length twoLimb)
      val () = Harness.checkInt "setBit mismatches on negated two-limb boundary values"
                 (0, countFailing (fn a => List.all (fn i =>
                        B.toString (B.setBit (toB a, i)) = s (setBitI (a, i))) positions) twoLimb)
      val () = Harness.checkInt "clearBit mismatches on negated two-limb boundary values"
                 (0, countFailing (fn a => List.all (fn i =>
                        B.toString (B.clearBit (toB a, i)) = s (clearBitI (a, i))) positions) twoLimb)
      val () = Harness.checkInt "bit mismatches on negated two-limb boundary values"
                 (0, countFailing (fn a => List.all (fn i => B.bit (toB a, i) = testBitI (a, i)) positions) twoLimb)
      val () = Harness.checkInt "notb mismatches on two-limb boundary values of either sign"
                 (0, countFailing (fn a => B.toString (B.notb (toB a)) = s (notI a)
                                           andalso B.toString (B.notb (toB (IntInf.~ a))) = s (notI (IntInf.~ a)))
                       twoLimb)
      fun pairMismatches (name, f, g) =
        Harness.checkInt (name ^ " mismatches on all sign mixes of two-limb boundary pairs")
          (0, countFailing (fn a =>
                let val ba = toB a and bn = toB (IntInf.~ a)
                in
                  List.all (fn b =>
                    let val bb = toB b and bm = toB (IntInf.~ b)
                    in
                      B.toString (f (ba, bb)) = s (g (a, b))
                      andalso B.toString (f (ba, bm)) = s (g (a, IntInf.~ b))
                      andalso B.toString (f (bn, bb)) = s (g (IntInf.~ a, b))
                      andalso B.toString (f (bn, bm)) = s (g (IntInf.~ a, IntInf.~ b))
                    end) twoLimb
                end) twoLimb)
      val () = List.app pairMismatches [("andb", B.andb, andI), ("orb", B.orb, orI), ("xorb", B.xorb, xorI)]
      (* longer boundary operands *)
      fun longer k =
        if k > 40 then ()
        else
          let
            val a = IntInf.~ (edgeLimbs (1 + randBelow 6))
            val b = signed (edgeLimbs (1 + randBelow 6))
            val ba = toB a and bb = toB b
          in
            Harness.checkStringList ("andb/orb/xorb/notb on boundary limbs #" ^ Int.toString k)
              ([s (andI (a, b)), s (orI (a, b)), s (xorI (a, b)), s (notI a)],
               List.map B.toString [B.andb (ba, bb), B.orb (ba, bb), B.xorb (ba, bb), B.notb ba]);
            longer (k + 1)
          end
      val () = longer 1
    in () end

  (* ---- S2: what open BigInt shadows ---- *)
  fun reviewOpen () =
    let
      val () = Harness.section "review: open BigInt"
      val () = Harness.checkString "factorial written under open BigInt, host operators qualified"
                 ("15511210043330985984000000", B.toString (factOpen 25))
      val x = IntInf.~ (IntInf.pow (2, 128))
      val () = Harness.checkStringList
                 "under open BigInt the comparison and division operators are the bignum ones"
                 ([ "true", "true", "false", "false", s x, "7", s (IntInf.div (x, 7)), s (IntInf.mod (x, 7))
                  , s (IntInf.quot (x, 7)), s (IntInf.rem (x, 7)) ],
                  openOps (toB x, B.fromInt 7))
    in () end

  (* ---- N1: gcd and lcm on operands of different lengths ---- *)
  fun reviewGcd () =
    let
      val () = Harness.section "review: gcd/lcm on unbalanced operands"
      fun gcdCase (la, lb, lg) =
        let
          val g = randLimbs lg
          val a = signed (g * randLimbs la) and b = signed (g * randLimbs lb)
          val ba = toB a and bb = toB b
          val expect = gcdI (a, b)
          val label = Int.toString la ^ "+" ^ Int.toString lg ^ " and "
                      ^ Int.toString lb ^ "+" ^ Int.toString lg ^ " limbs"
        in
          Harness.checkStringList ("gcd, both orders, and lcm: " ^ label)
            ([s expect, s expect, s (IntInf.div (IntInf.abs (a * b), expect))],
             [B.toString (B.gcd (ba, bb)), B.toString (B.gcd (bb, ba)), B.toString (B.lcm (ba, bb))])
        end
      val () = List.app gcdCase
                 [ (1, 2, 1), (2, 1, 1), (1, 40, 1), (40, 1, 2), (2, 3, 1), (3, 40, 3), (33, 300, 2)
                 , (300, 33, 5), (64, 65, 1), (100, 100, 4), (5, 200, 1), (1, 300, 1), (150, 151, 30) ]
      (* the shorter operand divides the longer one: the division step
         leaves no remainder *)
      val () = List.app (fn (la, lb) =>
                 let
                   val b = edgeLimbs lb
                   val a = b * randLimbs la
                 in
                   Harness.checkStringList
                     ("gcd when one operand divides the other, " ^ Int.toString la ^ " x "
                      ^ Int.toString lb ^ " limbs")
                     ([s b, s b, s b, s a],
                      [ B.toString (B.gcd (toB a, toB b)), B.toString (B.gcd (toB b, toB (IntInf.~ a)))
                      , B.toString (B.gcd (toB (IntInf.~ a), toB (IntInf.~ b)))
                      , B.toString (B.lcm (toB a, toB (IntInf.~ b))) ])
                 end)
                 [(1, 1), (1, 5), (7, 2), (40, 1), (60, 33), (200, 3)]
      (* powers of two: the shared factor is mostly trailing zeros *)
      val () = List.app (fn (i, j) =>
                 let
                   val a = IntInf.pow (2, i) * 45 and b = IntInf.pow (2, j) * 21
                   val g = s (3 * IntInf.pow (2, Int.min (i, j)))
                 in
                   Harness.checkStringList ("gcd (45 * 2^" ^ Int.toString i ^ ", 21 * 2^" ^ Int.toString j ^ ")")
                     ([g, g], [B.toString (B.gcd (toB a, toB b)), B.toString (B.gcd (toB b, toB a))])
                 end)
                 [(0, 0), (5000, 70), (70, 5000), (31, 32), (32, 33), (64, 6400), (3200, 3200), (1, 9999)]
      val a = randLimbs 200
      val ba = toB a
      val () = Harness.checkStringList "gcd and lcm with 0 and 1 beside a 200-limb operand"
                 ([s a, s a, "1", "1", s a, "0"],
                  List.map B.toString
                    [ B.gcd (ba, B.zero), B.gcd (B.zero, B.~ ba), B.gcd (ba, B.one), B.gcd (B.one, B.~ ba)
                    , B.lcm (B.~ ba, B.one), B.lcm (ba, B.zero) ])
      (* A pair far out of balance with a known answer: 7 divides the
         Fibonacci number F(n) exactly when 8 divides n, and 49 divides it
         only when 56 does, so gcd (7^60000, F(5000)) = 7.  With one pass per
         bit of the longer operand this single call took seconds. *)
      fun fib n = let fun go (i, x, y) = if i = 0 then x else go (i - 1, y, B.add (x, y))
                  in go (n, B.zero, B.one) end
      val f5000 = fib 5000
      val seven = B.fromInt 7
      val p = B.powInt (seven, 60000)
      val () = Harness.check "7 divides F(5000) and 49 does not"
                 (B.isZero (B.mod (f5000, seven)) andalso not (B.isZero (B.mod (f5000, B.fromInt 49))))
      val () = Harness.checkStringList "gcd (7^60000, F(5000)) = 7, both orders"
                 (["7", "7"], [B.toString (B.gcd (p, f5000)), B.toString (B.gcd (B.~ f5000, p))])
      val () = Harness.check "lcm (7^60000, F(5000)) = 7^59999 * F(5000)"
                 (B.lcm (p, f5000) = B.mul (B.powInt (seven, 59999), f5000))
    in () end

  (* ---- N2: toLarge / fromLarge across the split sizes ---- *)
  fun reviewLarge () =
    let
      val () = Harness.section "review: toLarge/fromLarge"
      val () = Harness.checkStringList "toLarge of small values"
                 (["0", "1", "~1", "4294967295", "4294967296", "~4294967296", "18446744073709551616"],
                  List.map (s o B.toLarge o fromS)
                    ["0", "1", "~1", "4294967295", "4294967296", "~4294967296", "18446744073709551616"])
      val () = Harness.checkStringList "fromLarge of small values"
                 (["0", "1", "~1", "4294967295", "4294967296", "~4294967296", "18446744073709551616"],
                  List.map (B.toString o B.fromLarge)
                    [0, 1, ~1, limbMax, two32, IntInf.~ two32, two32 * two32])
      val () = Harness.check "fromLarge 0 is the canonical zero" (B.fromLarge 0 = B.zero andalso B.isZero (B.fromLarge 0))
      (* limb counts on both sides of every halving of the conversion *)
      fun sizeCase n =
        let
          val top = IntInf.pow (2, 32 * n)
          val values = [ randLimbs n, edgeLimbs n, top - 1, IntInf.pow (2, 32 * (n - 1)), top, top + 1
                       , IntInf.pow (2, 32 * n - 1), top - IntInf.pow (2, 16 * n) ]
          fun ok x =
            let val b = toB x          (* through decimal text, not through toLarge *)
            in
              B.toLarge b = x andalso B.fromLarge x = b
              andalso B.toString (B.fromLarge x) = s x andalso s (B.toLarge b) = B.toString b
            end
        in
          Harness.checkInt ("toLarge/fromLarge mismatches at " ^ Int.toString n ^ " limbs, both signs")
            (0, countFailing (fn x => ok x andalso ok (IntInf.~ x)) values)
        end
      val () = List.app sizeCase
                 (List.tabulate (20, fn i => i + 1)
                  @ [31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 600])
      (* a long value built on each side without any text *)
      val k = 32 * 2000 + 7
      val bigB = B.sub (B.shl (B.one, k), B.fromInt 12345)
      val bigI = IntInf.<< (1, Word.fromInt k) - 12345
      val () = Harness.check "2^64007 - 12345: toLarge, fromLarge and back, both signs"
                 (B.toLarge bigB = bigI andalso B.fromLarge bigI = bigB
                  andalso B.toLarge (B.~ bigB) = IntInf.~ bigI andalso B.fromLarge (IntInf.~ bigI) = B.~ bigB
                  andalso IntInf.log2 (B.toLarge bigB) = k - 1 andalso B.log2 (B.fromLarge bigI) = k - 1)
      val sq = B.mul (bigB, bigB)
      val () = Harness.check "(2^64007 - 12345)^2 agrees with IntInf's product"
                 (B.toLarge sq = bigI * bigI andalso B.fromLarge (bigI * bigI) = sq)
    in () end

  (* ---- N3: radices 2, 4, 8, 16 and 32 ---- *)
  fun reviewPow2Radix () =
    let
      val () = Harness.section "review: power-of-two radices"
      val digitChars = "0123456789abcdefghijklmnopqrstuvwxyz"
      (* one digit at a time, by division *)
      fun refRadix (r : int) (x : IntInf.int) : string =
        let
          val rr = IntInf.fromInt r
          fun loop (x, acc) =
            if x = 0 then acc
            else loop (IntInf.quot (x, rr), String.sub (digitChars, IntInf.toInt (IntInf.rem (x, rr))) :: acc)
        in
          if x = 0 then "0"
          else if x < 0 then "~" ^ String.implode (loop (IntInf.~ x, []))
          else String.implode (loop (x, []))
        end
      val radices = [2, 4, 8, 16, 32]
      (* values whose bit lengths sit on and beside every digit and limb
         boundary *)
      val samples =
        [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 33, limbHigh - 1, limbHigh, limbMax, two32, two32 + 1]
        @ List.concat (List.tabulate (14, fn i =>
            let val p = IntInf.pow (2, 27 + i) in [p - 1, p, p + 1] end))
        @ List.concat (List.map (fn k =>
            let val p = IntInf.pow (2, k) in [p - 1, p, p + 1] end)
            [59, 60, 61, 62, 63, 64, 65, 66, 95, 96, 97, 100, 125, 127, 128, 129, 130, 160, 255, 256, 320])
        @ List.concat (List.map (fn n => [randLimbs n, edgeLimbs n, edgeLimbs n])
            [1, 2, 3, 4, 5, 6, 7, 8, 9, 31, 32, 33, 64, 100])
      fun row r =
        let
          val sr = Int.toString r
          fun both x = [x, IntInf.~ x]
          val xs = List.concat (List.map both samples)
          fun ok x =
            let
              val text = refRadix r x
              val b = toB x
              val upper = String.map Char.toUpper text
              val mag = if x < 0 then String.extract (text, 1, NONE) else text
            in
              B.toStringBase r b = text
              andalso B.toStringRadix (B.fromInt r) b = text
              andalso B.fromStringRadix r text = SOME b
              andalso B.fromStringRadix r upper = SOME b
              andalso B.fromStringRadix r ("000" ^ mag) = SOME (B.abs b)
              andalso B.fromStringRadix r ("-0" ^ mag) = SOME (B.~ (B.abs b))
              andalso B.fromStringRadix r ("+" ^ mag) = SOME (B.abs b)
            end
        in
          Harness.checkInt ("radix " ^ sr ^ " mismatches against digit-at-a-time conversion on "
                            ^ Int.toString (List.length xs) ^ " values")
            (0, countFailing ok xs)
        end
      val () = List.app row radices
      (* fmt and scan take the same path *)
      val () = List.app (fn (name, rdx) =>
                 Harness.checkInt ("fmt/scan " ^ name ^ " mismatches against IntInf.fmt/IntInf.scan")
                   (0, countFailing (fn x =>
                          let val t = IntInf.fmt rdx x
                          in
                            B.fmt rdx (toB x) = t
                            andalso StringCvt.scanString (B.scan rdx) (t ^ "!") = SOME (toB x)
                            andalso Option.map B.toLarge (StringCvt.scanString (B.scan rdx) ("  " ^ t ^ "zz"))
                                    = StringCvt.scanString (IntInf.scan rdx) ("  " ^ t ^ "zz")
                          end)
                        (samples @ List.map IntInf.~ samples)))
                 [("BIN", StringCvt.BIN), ("OCT", StringCvt.OCT), ("HEX", StringCvt.HEX)]
      (* rejected input: a character that is not a digit of the radix, at
         the front, in the middle and at the end of a long numeral *)
      fun rejects r =
        let
          val good = CharVector.tabulate (200, fn i => String.sub (digitChars, Int.mod (i * 7 + 1, r)))
          val bad = [String.sub (digitChars, r), #" ", #"_", #"~", #"-", #".", Char.chr 0, Char.chr 255, #"z", #"Z"]
          fun put (c, at) = String.substring (good, 0, at) ^ String.str c ^ String.extract (good, at + 1, NONE)
        in
          Harness.check ("fromStringRadix " ^ Int.toString r ^ " rejects a non-digit anywhere in 200 digits")
            (isSome (B.fromStringRadix r good)
             andalso List.all (fn c =>
                       List.all (fn at => not (isSome (B.fromStringRadix r (put (c, at)))))
                         [1, 2, 31, 32, 33, 63, 64, 100, 198, 199]
                       andalso (c = #"~" orelse c = #"-" orelse not (isSome (B.fromStringRadix r (put (c, 0))))))
                     bad)
        end
      val () = List.app rejects radices
      val () = Harness.checkStringList "zero in power-of-two radices"
                 (["0", "0", "0", "0", "0", "0", "0"],
                  [ B.toStringBase 2 B.zero, B.toStringBase 32 B.zero
                  , B.toString (valOf (B.fromStringRadix 2 "0")), B.toString (valOf (B.fromStringRadix 2 "~0000"))
                  , B.toString (valOf (B.fromStringRadix 16 (CharVector.tabulate (100, fn _ => #"0"))))
                  , B.toString (valOf (B.fromStringRadix 32 "-00")), B.toString (valOf (B.fromStringRadix 8 "+0")) ])
      val () = Harness.check "a sign with no digits is NONE in power-of-two radices"
                 (List.all (fn r => List.all (fn t => not (isSome (B.fromStringRadix r t))) ["", "~", "-", "+", "~~1", "+-1"])
                    radices)
      (* 120,000-digit numerals, checked against the byte codec, which
         shares no code with the text path *)
      val nHex = 120000
      val hex = CharVector.tabulate (nHex, fn i =>
                  String.sub (digitChars, if i = 0 then 9 else Int.mod (i * 11 + Int.div (i, 7), 16)))
      fun hexVal c = if Char.isDigit c then Char.ord c - 48 else Char.ord c - 87
      val bytes = Word8Vector.tabulate (Int.div (nHex, 2), fn i =>
                    Word8.fromInt (16 * hexVal (String.sub (hex, 2 * i)) + hexVal (String.sub (hex, 2 * i + 1))))
      val v = valOf (B.fromStringRadix 16 hex)
      val () = Harness.check "120,000 hex digits: same value as the byte string they spell"
                 (v = B.fromBytes bytes andalso B.toBytes v = bytes
                  andalso B.bitLength v = 4 * nHex andalso B.toStringBase 16 v = hex
                  andalso B.fmt StringCvt.HEX v = String.map Char.toUpper hex)
      val bin = String.translate (fn c =>
                  let val d = hexVal c
                      fun bit k = if Int.mod (Int.div (d, k), 2) = 1 then "1" else "0"
                  in bit 8 ^ bit 4 ^ bit 2 ^ bit 1 end) hex
      val () = Harness.check "the same value in 480,000 binary digits"
                 (String.size bin = 4 * nHex andalso B.toStringBase 2 v = bin
                  andalso B.fromStringRadix 2 bin = SOME v
                  andalso B.fromStringRadix 2 ("~000" ^ bin) = SOME (B.~ v))
      val () = List.app (fn r =>
                 let val t = B.toStringBase r v
                     val bits = case r of 4 => 2 | 8 => 3 | _ => 5
                 in
                   Harness.check ("the same value through radix " ^ Int.toString r)
                     (String.size t = Int.div (4 * nHex + bits - 1, bits)
                      andalso B.fromStringRadix r t = SOME v
                      andalso B.fromStringRadix r (String.map Char.toUpper t) = SOME v
                      andalso B.toStringBase r (B.~ v) = "~" ^ t
                      andalso String.sub (t, 0) <> #"0")
                 end)
                 [4, 8, 32]
      (* radix 8 and 32 digits straddle limb boundaries: compare a long
         value with the digit-at-a-time reference too *)
      val x = randLimbs 250
      val () = Harness.checkStringList "250 random limbs in radices 2, 4, 8, 16, 32"
                 (List.map (fn r => refRadix r x) radices,
                  List.map (fn r => B.toStringBase r (B.fromLarge x)) radices)
      val () = Harness.check "and parsed back"
                 (List.all (fn r => B.fromStringRadix r (refRadix r x) = SOME (toB x)) radices)
    in () end

  fun reviewFixes () =
    ( reviewBits ()
    ; reviewOpen ()
    ; reviewGcd ()
    ; reviewLarge ()
    ; reviewPow2Radix () )

  fun runAll () =
    ( conversions ()
    ; crossCheck ()
    ; radix ()
    ; powGcd ()
    ; modpowTests ()
    ; factorials ()
    ; primality ()
    ; roots ()
    ; bitwise ()
    ; shifts ()
    ; bitProbes ()
    ; bytes ()
    ; properties ()
    ; bigOperands ()
    ; division ()
    ; textInterop ()
    ; modpowBig ()
    ; integerParity ()
    ; numberTheory ()
    ; bytesMore ()
    ; edgePaths ()
    ; reviewFixes () )

  fun run () = (Harness.reset (); runAll (); Harness.run ())
end
