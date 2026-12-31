module

public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.Analysis.AsymptoticField.Tropical.DiffRules.Diff
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Matrix

/-!
# Matrix rules

* Tropical rules in the `AsymptoticField.Tropical.MatRules` scope
  (typically also open scoped `DiffRules`). Designed for use with
  three-dimensional matrices over Col.
* A tangent-plane choice for Col.
-/

open OAI.Combinatorics.Fin OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace Tropical

/-! ## Tropical rules -/

open AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise DiffRules

namespace MatRules

variable [Scale]

attribute [scoped trop_rule] norm_matMul_le Matrix.norm_transpose norm_mulVec_le
  norm_dotProduct_le norm_crossProduct_le

variable (A B : AsymptoticMatrix3)

@[scoped trop_rule] lemma adj : ‖A.adjugate‖ ≤ ‖A‖ ^ 2 := norm_adjugate_le A

@[scoped trop_rule] lemma inv : ‖A⁻¹‖ ≤ ‖A.det‖⁻¹ * ‖A‖ ^ 2 := norm_inv_matrix_le A

@[scoped trop_rule] lemma det : ‖A.det‖ ≤ ‖A‖ ^ 3 := norm_det_le A

lemma row (i) : ‖A i‖ ≤ ‖A‖ := norm_le_pi_norm _ _

@[scoped trop_rule] lemma transpose_sub : ‖Aᵀ - Bᵀ‖ = ‖A - B‖ :=
  Matrix.norm_transpose _

@[scoped trop_rule]
lemma mulVec_sub (u v : AsymptoticVector3) :
    ‖A *ᵥ u - B *ᵥ v‖ ≤ max (‖A‖ * ‖u - v‖) (‖A - B‖ * ‖v‖) := by
  rw [← sub_add_sub_cancel _ (A *ᵥ v), ← Matrix.mulVec_sub, ← Matrix.sub_mulVec]
  trop []

@[scoped trop_rule]
lemma mul_sub (C D : AsymptoticMatrix3) :
    ‖A * C - B * D‖ ≤ max (‖A‖ * ‖C - D‖) (‖A - B‖ * ‖D‖) := by
  rw [← sub_add_sub_cancel _ (A * D), ← _root_.mul_sub, ← sub_mul]
  trop []

@[scoped trop_rule]
lemma dot_sub (u v x y : AsymptoticVector3) :
    ‖u ⬝ᵥ x - v ⬝ᵥ y‖ ≤ max (‖u‖ * ‖x - y‖) (‖u - v‖ * ‖y‖) := by
  rw [← sub_add_sub_cancel _ (u ⬝ᵥ y), ← dotProduct_sub, ← sub_dotProduct]
  trop []

@[scoped trop_rule]
lemma cross_sub (u v x y : AsymptoticVector3) :
    ‖crossProduct u x - crossProduct v y‖ ≤ max (‖u‖ * ‖x - y‖) (‖u - v‖ * ‖y‖) := by
  rw [norm_sub_rev, max_comm, norm_sub_rev x, norm_sub_rev u]
  exact norm_cross_sub_cross_le v y u x

lemma det_eq : A.det = A 0 ⬝ᵥ (crossProduct (A 1) (A 2)) := by
  rw [triple_product_eq_det]
  congr 1
  ext i j; cases i using cases_fin_three <;> rfl

@[scoped trop_rule]
lemma det_sub : ‖A.det - B.det‖ ≤ ‖A - B‖ * max ‖A‖ ‖B‖ ^ 2 := by
  rw [det_eq, det_eq]
  have r i : ‖A i - B i‖ ≤ ‖A - B‖ := row (A - B) i
  trop [row A 0, row A 1, row B 1, row B 2, r 0, r 1, r 2]

lemma det_near {A : AsymptoticMatrix3} (h : ‖A - 1‖ < 1) : ‖A.det - 1‖ < 1 := by
  have t := det_sub A 1
  rw [Matrix.det_one, um_eq_one h, norm_one, max_self, one_pow, mul_one] at t
  exact t.trans_lt h

lemma det_pos {A : AsymptoticMatrix3} (h : ‖A - 1‖ < 1) : 0 < A.det :=
  (sub_lt_self_iff 1).mp (col_lt zero_le_one ((um_symm_lt (det_near h)).trans_eq norm_one.symm))

lemma det_add_pos {A : AsymptoticMatrix3} (h : ‖A‖ < 1) : 0 < (1 + A).det :=
  det_pos (by rwa [add_sub_cancel_left])

lemma inv_sub (ha : IsUnit A.det) (hb : IsUnit B.det) :
    ‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖A - B‖ * ‖B⁻¹‖ := by
  rw [Matrix.inv_sub_inv (iff_of_true (A.isUnit_iff_isUnit_det.mpr ha)
    (B.isUnit_iff_isUnit_det.mpr hb)), norm_sub_rev A]
  trop []

end MatRules

/-! ## Tangent planes -/

section

open Matrix
open scoped MatRules

variable [Scale]

/-- Choose a rank-at-most-two horizontal readout of A by dropping
a rank-one contribution. Normalize at a maximal entry of the third
row (if that row isn't zero). -/
lemma tangent_choice (A : AsymptoticMatrix3) :
    ∃ t n : AsymptoticVector3, ‖t‖ ≤ 1 ∧ ‖n‖ = 1 ∧
      ∀ i, (A *ᵥ ((1 - vecMulVec t n) *ᵥ asymptoticUnitVec i)) 2 = 0 := by
  obtain ⟨j, e⟩ := (IsGreatest.pi_norm (A 2)).1
  change ‖A 2 j‖ = _ at e
  by_cases z : A 2 j = 0
  · have a : A 2 = 0 := norm_eq_zero.mp (by rw [← e, z, norm_zero])
    exact ⟨asymptoticUnitVec j, asymptoticUnitVec j,
      (norm_asymptoticUnitVec _).le, norm_asymptoticUnitVec _, fun _ => by
      change A 2 ⬝ᵥ _ = _
      rw [a, zero_dotProduct]⟩

  refine ⟨asymptoticUnitVec j, (A 2 j)⁻¹ • A 2, (norm_asymptoticUnitVec _).le,
    by rw [norm_smul, norm_inv, ← e, inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)], fun i => ?_⟩
  rw [sub_mulVec, one_mulVec, outer_mulVec]
  change A 2 ⬝ᵥ _ = _
  rw [dotProduct_sub, dotProduct_smul, smul_dotProduct]
  simp [asymptoticUnitVec, mul_comm (A 2 j)⁻¹, z]

lemma tangent_le (A : AsymptoticMatrix3) {t n : AsymptoticVector3} (ht : ‖t‖ ≤ 1) (hn : ‖n‖ ≤ 1) (i) :
    ‖A *ᵥ ((1 - vecMulVec t n) *ᵥ asymptoticUnitVec i)‖ ≤ ‖A‖ := by
  rw [sub_mulVec, one_mulVec, outer_mulVec]
  trop [ht, hn, norm_asymptoticUnitVec i]

end

end Tropical

end

end OAI.Analysis.AsymptoticField
