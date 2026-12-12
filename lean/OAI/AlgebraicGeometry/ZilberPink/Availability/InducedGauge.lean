module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeOperations

/-!
# Induced gauges exist

Via maximum minor (adapted from MatrixApprox.Factor).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q r : V → Prop}
variable {i j k l : Type}
variable [Fintype i] [DecidableEq i]
variable [Fintype j] [DecidableEq j]
variable [Fintype k] [DecidableEq k]
variable [Fintype l] [DecidableEq l]

open MatrixApprox Function

variable (p) [AddCut p] [OneCut p]

lemma exists_descend (D : GL i K) {f : Matrix j i K} (hs : Surjective f.mulVec) :
    ∃ E, Descend p D E f := by
  let A := f * D.val
  have h : Surjective A.mulVec := msurj_mul hs (msurj_gl D)
  obtain ⟨u,hu⟩ := minj_exists_rows_unit (minj_transpose.mpr h)
  rw [Matrix.isUnit_iff_isUnit_det, ← transpose_submatrix, det_transpose] at hu
  have : Nonempty (j → i) := ⟨u⟩
  obtain ⟨w,hw⟩ := Finite.exists_max fun w : j → i => abv V (A.submatrix id w).det
  have hp : 0 < abv V (A.submatrix id w).det :=
    lt_of_lt_of_le (AbsoluteValue.pos_iff _ |>.mpr hu.ne_zero) (hw u)
  have hn : (A.submatrix id w).det ≠ 0 := (AbsoluteValue.pos_iff _).mp hp
  obtain ⟨E,he⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  refine ⟨E,Descend.mk' (m := E⁻¹.val * A) ?_ ?_ ?_ (max_basisMap w)⟩
  · rw [← Matrix.mul_assoc, E.mul_inv, Matrix.one_mul]

  · rw [Matrix.coe_units_inv,he]
    intro a b
    refine Holds.of_le (OneCut.one (p := p)) (le_of_mul_le_mul_right ?_ hp)
    have ht := hw (Function.update w a b)
    rw [det_minor_update_col hn, submatrix_id_id, map_mul] at ht
    rwa [one_mul]
  · rw [Matrix.mul_assoc,mul_basisMap,← he,E.inv_mul]

lemma exists_inherit (E : GL j K) {f : Matrix j i K} (hi : Injective f.mulVec) :
    ∃ D, Inherit p D E f := by
  obtain ⟨D,h⟩ := exists_descend p (glDual E) (msurj_transpose.mpr hi)
  exact ⟨_,h.dual⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
