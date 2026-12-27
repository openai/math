module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Weights

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightModel

/-!
# Operations preserving de Rham, crystalline, and weight bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {X : LocalRep p ι} {Y : LocalRep p κ}

lemma IsCris.isDR (h : X.IsCris) : X.IsDR := by
  exact (isDR_iff _).mpr h.adm.isPotST

namespace IsDR

variable (p ι) in
lemma triv : (triv ℤ_[p] (GalAbs ℚ_[p]) ι).IsDR := by
  exact (trivFacts p ι).1.isDR

lemma sum (h : X.IsDR) (k : Y.IsDR) : (X.sum Y).IsDR := by
  exact (isDR_iff _).mpr ((h.potential.prod k.potential).iso (X.VSumIso Y))

lemma dual (h : X.IsDR) : X.dual.IsDR := by
  exact (isDR_iff _).mpr (h.potential.dual.iso X.VDualIso)

lemma tensor (h : X.IsDR) (k : Y.IsDR) : (X.tensor Y).IsDR := by
  exact (isDR_iff _).mpr ((h.potential.tensor k.potential).iso (X.VTensorIso Y))

lemma tateTwist (h : X.IsDR) : X.tateTwist.IsDR := by
  exact (isDR_iff _).mpr ((h.potential.tensor (tateFacts p Unit).1.isPotST).iso X.VTwistIso)

lemma cartier (h : X.IsDR) : X.cartier.IsDR := h.dual.tateTwist

variable (p ι) in
lemma tate : (tate p ι).IsDR := (triv ..).tateTwist

end IsDR

namespace IsCris

variable (p ι) in
lemma triv : (triv ℤ_[p] (GalAbs ℚ_[p]) ι).IsCris := by
  exact (trivFacts p ι).1

lemma sum (h : X.IsCris) (k : Y.IsCris) : (X.sum Y).IsCris := by
  exact (isCris_iff _).mpr ((h.adm.prod k.adm).iso (X.VSumIso Y))

lemma dual (h : X.IsCris) : X.dual.IsCris := by
  exact (isCris_iff _).mpr (h.adm.dual.iso X.VDualIso)

lemma tensor (h : X.IsCris) (k : Y.IsCris) : (X.tensor Y).IsCris := by
  exact (isCris_iff _).mpr ((h.adm.tensor k.adm).iso (X.VTensorIso Y))

lemma tateTwist (h : X.IsCris) : X.tateTwist.IsCris := by
  exact (isCris_iff _).mpr ((h.adm.tensor (tateFacts p Unit).1).iso X.VTwistIso)

lemma cartier (h : X.IsCris) : X.cartier.IsCris := h.dual.tateTwist

variable (p ι) in
lemma tate : (tate p ι).IsCris := (triv ..).tateTwist

end IsCris

namespace DRWeights

variable {lo hi lo' hi' : ℤ}

lemma isDR (h : X.DRWeights lo hi) : X.IsDR := by
  exact ((drWeights_iff ..).mp h).1

lemma mono (h : X.DRWeights lo hi) (l : lo' ≤ lo) (u : hi ≤ hi') :
    X.DRWeights lo' hi' := by
  exact (drWeights_iff ..).mpr ⟨h.isDR, h.weights.widen l u⟩

lemma totalWeight_bounds (h : X.DRWeights lo hi) :
    Fintype.card ι * lo ≤ X.totalWeight ∧ X.totalWeight ≤ Fintype.card ι * hi := by
  exact h.isDR.weight_bounds h.weights

variable (p ι) in
lemma triv : (triv ℤ_[p] (GalAbs ℚ_[p]) ι).DRWeights 0 0 := by
  exact (trivFacts p ι).2

lemma sum (h : X.DRWeights lo hi) (k : Y.DRWeights lo hi) :
    (X.sum Y).DRWeights lo hi := by
  exact (drWeights_iff ..).mpr ⟨h.isDR.sum k.isDR,
    (h.weights.prod k.weights).iso (X.VSumIso Y)⟩

lemma dual (h : X.DRWeights lo hi) : X.dual.DRWeights (-hi) (-lo) := by
  exact (drWeights_iff ..).mpr ⟨h.isDR.dual,
    (h.weights.dual h.isDR.adm).iso X.VDualIso⟩

lemma tensor (h : X.DRWeights lo hi) (k : Y.DRWeights lo' hi') :
    (X.tensor Y).DRWeights (lo+lo') (hi+hi') := by
  exact (drWeights_iff ..).mpr ⟨h.isDR.tensor k.isDR,
    (h.weights.tensor k.weights h.isDR.adm k.isDR.adm).iso (X.VTensorIso Y)⟩

lemma tateTwist (h : X.DRWeights lo hi) : X.tateTwist.DRWeights (lo+1) (hi+1) := by
  exact (drWeights_iff ..).mpr ⟨h.isDR.tateTwist,
    (h.weights.tensor (tateFacts p Unit).2 h.isDR.adm (tateFacts p Unit).1.isDR).iso X.VTwistIso⟩

lemma cartier (h : X.DRWeights lo hi) : X.cartier.DRWeights (1-hi) (1-lo) := by
  rw [sub_eq_neg_add, sub_eq_neg_add]
  exact h.dual.tateTwist

variable (p ι) in
lemma tate : (tate p ι).DRWeights 1 1 := (triv ..).tateTwist

end DRWeights

lemma IsDR.exists_drWeights (h : X.IsDR) : ∃ lo hi, X.DRWeights lo hi := by
  exact someWeights h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
