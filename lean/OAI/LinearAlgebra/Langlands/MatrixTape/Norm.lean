module

public import OAI.LinearAlgebra.Langlands.MatrixTape.Rep
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Isometries and norms on matrix tapes
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands.MatrixTape

variable {ι G L : Type*} {d : ι → ℕ} [Fintype ι] [NormedField L]

theorem norm_entry_le (M : Blocks d L) (i j k) :
    ‖M i j k‖ ≤ ‖flat M‖ :=
  norm_le_pi_norm (flat M) ⟨i, j, k⟩

theorem norm_flat_le_iff (M : Blocks d L) {r : ℝ} (hr : 0 ≤ r) :
    ‖flat M‖ ≤ r ↔ ∀ i j k, ‖M i j k‖ ≤ r := by
  simp only [pi_norm_le_iff_of_nonneg hr, Sigma.forall, Prod.forall, flat_mk]

theorem norm_col_one (hd : ∀ i, 0 < d i) (α : ι → L) :
    ‖col (d := d) α 1‖ = ‖α‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    rintro ⟨i, j, k⟩
    rw [col_mk, Pi.one_apply, Matrix.one_apply]
    split
    · rw [mul_one]
      exact norm_le_pi_norm _ _
    · rw [mul_zero, norm_zero]
      exact norm_nonneg _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    let j : Fin (d i) := ⟨0, hd i⟩
    simpa using norm_le_pi_norm (col (d := d) α 1) ⟨i, j, j⟩

theorem norm_row (β : ι → L) (M : Blocks d L) :
    ‖row β M‖ = ‖col β M‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    rintro ⟨i, j, k⟩
    exact norm_le_pi_norm (col β M) ⟨i, k, j⟩
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact norm_le_pi_norm (row β M) ⟨i.1, i.2.swap⟩

variable [IsUltrametricDist L]

theorem norm_flat_mul_le (M N : Blocks d L) :
    ‖flat (M * N)‖ ≤ ‖flat M‖ * ‖flat N‖ := by
  have hn := mul_nonneg (norm_nonneg (flat M)) (norm_nonneg (flat N))
  rw [norm_flat_le_iff _ hn]
  intro i j k
  rw [Pi.mul_apply, Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hn
  intro a _
  rw [norm_mul]
  exact mul_le_mul (norm_entry_le ..) (norm_entry_le ..) (norm_nonneg _) (norm_nonneg _)

namespace Integral

variable [Group G] {ρ : G →* Blocks d L}

theorem norm_left (h : Integral ρ) (g : G) (x : Shape d → L) :
    ‖left (ρ g) x‖ = ‖x‖ := by
  have aux (g : G) (x : Shape d → L) : ‖left (ρ g) x‖ ≤ ‖x‖ :=
    (norm_flat_mul_le (ρ g) (unflat x)).trans (mul_le_of_le_one_left (norm_nonneg _) (h g))
  apply le_antisymm (aux g x)
  simpa only [← left_mul, ← map_mul, inv_mul_cancel, map_one, left_one]
    using aux g⁻¹ (left (ρ g) x)

theorem norm_right (h : Integral ρ) (g : G) (x : Shape d → L) :
    ‖right (ρ g) x‖ = ‖x‖ := by
  have aux (g : G) (x : Shape d → L) : ‖right (ρ g) x‖ ≤ ‖x‖ :=
    (norm_flat_mul_le (unflat x) (ρ g)).trans (mul_le_of_le_one_right (norm_nonneg _) (h g))
  apply le_antisymm (aux g x)
  simpa only [← right_mul, ← map_mul, mul_inv_cancel, map_one, right_one]
    using aux g⁻¹ (right (ρ g) x)

theorem norm_col (h : Integral ρ) (hd : ∀ i, 0 < d i) (g : G) (α : ι → L) :
    ‖col α (ρ g)‖ = ‖α‖ := by
  simpa only [left_col, mul_one, norm_col_one hd] using h.norm_left g (col α 1)

theorem norm_row (h : Integral ρ) (hd : ∀ i, 0 < d i) (g : G) (β : ι → L) :
    ‖row β (ρ g)‖ = ‖β‖ := by rw [MatrixTape.norm_row, h.norm_col hd]

/-- Left multiplication, bundled as a linear isometry. -/
def leftIso (h : Integral ρ) (g : G) : (Shape d → L) ≃ₗᵢ[L] (Shape d → L) where
  __ := left (ρ g)
  invFun := left (ρ g⁻¹)
  left_inv x := by
    change left _ (left _ x) = x
    rw [← left_mul, ← map_mul, inv_mul_cancel, map_one, left_one]
  right_inv x := by
    change left _ (left _ x) = x
    rw [← left_mul, ← map_mul, mul_inv_cancel, map_one, left_one]
  norm_map' := h.norm_left g

@[simp] theorem leftIso_apply (h : Integral ρ) (g : G) (x) :
    h.leftIso g x = left (ρ g) x := rfl

@[simp] theorem leftIso_symm_apply (h : Integral ρ) (g : G) (x) :
    (h.leftIso g).symm x = left (ρ g⁻¹) x := rfl

/-- Right multiplication, bundled as a linear isometry. -/
def rightIso (h : Integral ρ) (g : G) : (Shape d → L) ≃ₗᵢ[L] (Shape d → L) where
  __ := right (ρ g)
  invFun := right (ρ g⁻¹)
  left_inv x := by
    change right _ (right _ x) = x
    rw [← right_mul, ← map_mul, mul_inv_cancel, map_one, right_one]
  right_inv x := by
    change right _ (right _ x) = x
    rw [← right_mul, ← map_mul, inv_mul_cancel, map_one, right_one]
  norm_map' := h.norm_right g

@[simp] theorem rightIso_apply (h : Integral ρ) (g : G) (x) :
    h.rightIso g x = right (ρ g) x := rfl

@[simp] theorem rightIso_symm_apply (h : Integral ρ) (g : G) (x) :
    (h.rightIso g).symm x = right (ρ g⁻¹) x := rfl

end Integral

end OAI.LinearAlgebra.Langlands.MatrixTape
