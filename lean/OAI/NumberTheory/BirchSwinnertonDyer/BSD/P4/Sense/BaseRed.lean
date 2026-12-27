module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Stain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SenseTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SenseTxn

/-! Reduction on the base slice (see Coherence for more). -/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open Log

abbrev matRed {n} (h : n ≤ S.n) :
    Txn (Obj.change (S.redOver h)) (TMap.id _) S.mat (S.withN n).mat :=
  (R.refine p).redTxn h S.B

theorem red_base {n} (h : n ≤ S.n) (v : Pt S.mat) :
    (S.red h 1).pt (S.basePt v) =
      (S.withN n).basePt ((S.matRed h).pt v) := by
  exact S.red_base_impl h v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
