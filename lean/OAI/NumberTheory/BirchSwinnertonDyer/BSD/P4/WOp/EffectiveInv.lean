module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EffectiveInvImpl

/-! # Clearance for an effective letter at a single finite precision -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2

namespace WOp
variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]

lemma effectiveInv_height_ready (S : Sense R p I) (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι) :
    (WAtom.effectiveInv A i c k (Sense.effectFee p (S.n * A.height) c)).op.Ready S := by
  exact S.effectiveInv_impl A i c k A.height_spec

lemma effectiveInv_low_ready (S : Sense R p I) (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι)
    (h : A.obj.DRWeights 0 1) :
    (WAtom.effectiveInv A i c k (Sense.effectFee p S.n c)).op.Ready S := by
  simpa only [A.height_eq_one.mpr h, mul_one] using effectiveInv_height_ready S A i c k

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
