module

public import OAI.Analysis.VectorCalculus.Definition

/-! # Cyclic rotation of coordinates -/

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus

/-- Cyclic rotation (x,y,z) ↦ (y,z,x). -/
def cyc3 : R3 ≃ₗᵢ[ℝ] R3 :=
  .piLpCongrLeft 2 ℝ ℝ (Equiv.addRight (1 : Fin 3)).symm

@[simp] lemma cyc3_apply (x : R3) (i : Fin 3) : cyc3 x i = x (i + 1) := rfl

@[simp] lemma cyc3_symm_apply (x : R3) (i : Fin 3) : cyc3.symm x i = x (i - 1) := by
  simpa only [sub_add_cancel, cyc3.apply_symm_apply] using (cyc3_apply (cyc3.symm x) (i - 1)).symm

lemma cyc3_unitVec (i : Fin 3) : cyc3 (unitVec i) = unitVec (i - 1) := by
  ext j
  rw [cyc3_apply]
  have hu (k : Fin 3) : unitVec k = PiLp.single 2 k (1 : ℝ) := rfl
  simp only [hu, PiLp.single_apply, eq_sub_iff_add_eq]

lemma cyc3_symm_unitVec (i : Fin 3) : cyc3.symm (unitVec i) = unitVec (i + 1) := by
  apply cyc3.injective
  rw [cyc3.apply_symm_apply, cyc3_unitVec, add_sub_cancel_right]

lemma cyc3_cyc3 (x : R3) : cyc3 (cyc3 x) = cyc3.symm x := by
  ext i
  rw [cyc3_apply, cyc3_apply, cyc3_symm_apply, add_assoc, sub_eq_add_neg]
  rfl

private lemma det_of_three (R : R3 →ₗ[ℝ] R3) (h : ∀ x, R (R (R x)) = x) : R.det = 1 := by
  have hc : R ∘ₗ (R ∘ₗ R) = LinearMap.id := LinearMap.ext h
  apply (show Odd 3 from ⟨1, rfl⟩).pow_injective
  beta_reduce
  rw [one_pow, pow_succ', sq, ← LinearMap.det_comp, ← LinearMap.det_comp, hc, LinearMap.det_id]

lemma det_cyc3 : cyc3.toLinearMap.det = 1 := by
  apply det_of_three
  intro x
  change cyc3 (cyc3 (cyc3 x)) = x
  rw [cyc3_cyc3, cyc3.symm_apply_apply]

lemma det_cyc3_symm : cyc3.symm.toLinearMap.det = 1 := by
  have h : cyc3.symm.toLinearMap = cyc3.toLinearMap ∘ₗ cyc3.toLinearMap :=
    LinearMap.ext fun x => (cyc3_cyc3 x).symm
  rw [h, LinearMap.det_comp, det_cyc3, mul_one]

end VectorCalculus

end

end OAI.Analysis
