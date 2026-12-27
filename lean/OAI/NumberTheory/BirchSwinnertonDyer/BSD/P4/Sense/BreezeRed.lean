module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseRed

/-! # Reduction compatibility -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)
variable {n : ℕ}

/-- Compatibility of wire points with reduction. -/
theorem red_breeze (h : n ≤ S.n) (a : Pole) (x) :
    (S.red h 1).pt (S.breeze.pt a x) =
      (S.withN n).breeze.pt a x := by
    rw [breeze_eq,breeze_eq,breezeCore_pt,breezeCore_pt,red_base]
    exact congrArg (S.withN n).basePt (((R.refine p).agreeTxn_red S.B h _).trans
      (congrArg ((R.refine p).agreeTxn n S.B).pt (R.red_wireTxn
        (B := S.B.ord) (i := ()) (x := S.dir) (pow_dvd_pow p.val h) rfl a x)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
