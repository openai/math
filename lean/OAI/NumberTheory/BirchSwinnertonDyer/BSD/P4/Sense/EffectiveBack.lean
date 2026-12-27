module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectiveBackImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GridShot

/-! # Evaluation on an effective column -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable (A : Primary) (i : I) (c : ℝ)

omit [R.World] [Finite I] [LinearOrder I] in
lemma clears_effective : (S.basis (Wrd.ins (.plus A) i c))⁻¹.Clears 0 := by
  exact S.clears_effective_impl A i c

lemma evalX_effective (k : A.obj.ι) (m) (hm)
    {d} (h : STw.ofTT p (WAtom.effective A i c k).op.cost ≤ d)
    (he : (S.net.cost m).val ≤ d) :
    ((WAtom.effective A i c k).op.evalX S).relax h =
      ((S.eta (.ins (.plus A) i c)).back m hm k).relax he := by
  exact S.evalX_effective_impl A i c k m hm h he

lemma nat_evalX_effective (k : A.obj.ι) :
    (((WAtom.effective A i c k).op.evalX S).relax (e := 0)
      (by simp [WAtom.op])).nat =
      (S.eta (.ins (.plus A) i c)).back0 (S.clears_effective A i c) k := by
  rw [S.evalX_effective A i c k 0 (S.clears_effective A i c) _ S.net.cost_zero_le]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
