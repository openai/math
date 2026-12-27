module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalCupInvariant

/-!
# A Lie-coordinate hypothesis on scores
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open P4

variable (A : AV ℚ) (p : Nat.Primes) {J : Matrix A.cof.ι A.cof.ι ℤ_[p]}

local notation "K" => ℚ_[p]

structure Expert (h : Coeff.CrossZ p A.cof A.cof J) (o : A.Score p) : Prop where
  cup (w) (x : A.boundedOver K) :
    o w (A.padicLogOver K x) =
      tateQ.inv p (ratPlace p).prolong.toRingHom
        ((h.pairQAt (ratPlace p).prolong.toRingHom).cup
          (A.kummerCofQ p (ratPlace p).prolong.toRingHom x.val) w)
  kill (x : A.boundedOver K) : o (A.kummerCofQ p (ratPlace p).prolong.toRingHom x.val) = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
