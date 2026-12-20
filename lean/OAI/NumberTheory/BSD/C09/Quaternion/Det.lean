module
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C09.Quaternion.Realify
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
## Determinant for quaternionic matrices

`Matrix.qdet` for a quaternionic square matrix, restricted as `QHerm.det`:
fourth root of absolute determinant of realification. Basic properties
including multiplicativity, triangular and rectangular determinant identities,
criterion for strict positive definiteness, rank-one update formula.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Matrix
open OAI.NumberTheory.BSD

theorem qdet_nonneg (A : Matrix ι ι ℍ) : 0 ≤ A.qdet := Real.sqrt_nonneg _

theorem qdet_pow_four [DecidableEq ι] (A : Matrix ι ι ℍ) :
    A.qdet ^ 4 = |A.qreal.det| := by
  rw [pow_mul _ 2 2, qdet_def, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]

theorem qdet_mul (A B : Matrix ι ι ℍ) : (A * B).qdet = A.qdet * B.qdet := by
  classical
  simp only [qdet_def, qreal_mul, det_mul, abs_mul, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]

@[simp] theorem qdet_one [DecidableEq ι] : (1 : Matrix ι ι ℍ).qdet = 1 := by
  simp [qdet_def]

@[simp] theorem qdet_conjTranspose (A : Matrix ι ι ℍ) : Aᴴ.qdet = A.qdet := by
  classical
  simp [qdet_def, qreal_conjTranspose]

theorem qdet_submatrix_equiv_self (A : Matrix ι ι ℍ) (e : κ ≃ ι) :
    (A.submatrix e e).qdet = A.qdet := by
  classical
  rw [qdet_def, qdet_def, qreal_submatrix,
    show Prod.map e (id : Fin 4 → _) = ⇑(e.prodCongr (Equiv.refl _)) from rfl,
    det_submatrix_equiv_self]

theorem qdet_one_add_mul_comm [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℍ) (B : Matrix κ ι ℍ) :
    (1 + A * B).qdet = (1 + B * A).qdet := by
  simp only [qdet_def, qreal_add, qreal_one, qreal_mul]
  rw [det_one_add_mul_comm]

theorem qdet_one_sub_mul_comm [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℍ) (B : Matrix κ ι ℍ) :
    (1 - A * B).qdet = (1 - B * A).qdet := by
  rw [sub_eq_add_neg, ← Matrix.neg_mul, qdet_one_add_mul_comm, Matrix.mul_neg, ← sub_eq_add_neg]

theorem qdet_fromBlocks_zero₂₁ (A : Matrix ι ι ℍ) (B : Matrix ι κ ℍ) (D : Matrix κ κ ℍ) :
    (fromBlocks A B 0 D).qdet = A.qdet * D.qdet := by
  classical
  simp only [qdet_def, qreal_fromBlocks, qreal_zero, det_submatrix_equiv_self,
    det_fromBlocks_zero₂₁, abs_mul, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]

theorem qdet_fromBlocks_zero₁₂ (A : Matrix ι ι ℍ) (C : Matrix κ ι ℍ) (D : Matrix κ κ ℍ) :
    (fromBlocks A 0 C D).qdet = A.qdet * D.qdet := by
  rw [← qdet_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
    qdet_fromBlocks_zero₂₁, qdet_conjTranspose, qdet_conjTranspose]

theorem qdet_isEmpty [IsEmpty ι] (A : Matrix ι ι ℍ) : A.qdet = 1 := by
  classical
  simp [qdet_def, det_isEmpty]

theorem qdet_zero [Nonempty ι] : (0 : Matrix ι ι ℍ).qdet = 0 := by
  classical
  simp [qdet_def]

@[fun_prop] theorem continuous_qdet : Continuous (qdet (ι := ι)) := by
  classical
  simp only [show qdet (ι := ι) = _ from funext qdet_def]
  fun_prop

theorem det_qreal_ne_zero [DecidableEq ι] {A : Matrix ι ι ℍ} :
    A.qreal.det ≠ 0 ↔ IsUnit A := by
  constructor
  · intro h
    rw [isUnit_iff_mul_qCol]
    intro x hx
    apply QCol.realEquiv.injective
    rw [map_zero]
    apply eq_zero_of_mulVec_eq_zero h
    rw [← QCol.realEquiv_mul, hx, map_zero]
  · intro h
    apply det_ne_zero_of_left_inverse (B := (Ring.inverse A).qreal)
    rw [← qreal_mul, Ring.inverse_mul_cancel _ h, qreal_one]

theorem qdet_pos_iff [DecidableEq ι] {A : Matrix ι ι ℍ} :
    0 < A.qdet ↔ IsUnit A := by
  rw [qdet_def, Real.sqrt_pos, Real.sqrt_pos, abs_pos, det_qreal_ne_zero]

theorem qdet_eq_zero [DecidableEq ι] {A : Matrix ι ι ℍ} :
    A.qdet = 0 ↔ ¬ IsUnit A := by
  rw [← qdet_pos_iff, not_lt, le_antisymm_iff, and_iff_left (qdet_nonneg A)]

theorem qdet_inverse [DecidableEq ι] (A : Matrix ι ι ℍ) :
    (Ring.inverse A).qdet = (A.qdet)⁻¹ := by
  cases isEmpty_or_nonempty ι
  · simp [qdet_isEmpty]
  by_cases h : IsUnit A
  · apply eq_inv_of_mul_eq_one_left
    rw [← qdet_mul, Ring.inverse_mul_cancel _ h, qdet_one]
  · rw [Ring.inverse_non_unit _ h, qdet_zero, qdet_eq_zero.mpr h, _root_.inv_zero]

theorem qreal_inverse [DecidableEq ι] (A : Matrix ι ι ℍ) :
    (Ring.inverse A).qreal = Ring.inverse A.qreal := by
  have hu : IsUnit A.qreal ↔ IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_qreal_ne_zero]
  by_cases h : IsUnit A
  · apply (hu.mpr h).mul_right_inj.mp
    rw [Ring.mul_inverse_cancel _ (hu.mpr h), ← qreal_mul, Ring.mul_inverse_cancel _ h, qreal_one]
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt hu.mp h), qreal_zero]

end Matrix

namespace OAI.NumberTheory.BSD.QHerm

theorem det_nonneg (A : QHerm ι) : 0 ≤ A.det := A.m.qdet_nonneg

@[simp] theorem det_one [DecidableEq ι] : (1 : QHerm ι).det = 1 := Matrix.qdet_one

theorem det_submatrix_equiv (A : QHerm ι) (e : κ ≃ ι) : (A.submatrix e).det = A.det :=
  A.m.qdet_submatrix_equiv_self e

theorem det_cong (A : QHerm ι) (M : Matrix ι ι ℍ) :
    (A.cong M).det = M.qdet ^ 2 * A.det := by
  simp only [det, cong_m, Matrix.qdet_mul, Matrix.qdet_conjTranspose]
  ring

@[simp] theorem det_inv [DecidableEq ι] (A : QHerm ι) : (A⁻¹).det = (A.det)⁻¹ :=
  A.m.qdet_inverse

@[fun_prop] theorem continuous_det : Continuous (det (ι := ι)) :=
  Matrix.continuous_qdet.comp continuous_m

theorem det_diagonal [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d).det = ∏ i, |d i| := by
  have h : ((diagonal d).m.qreal).det = (∏ i, d i) ^ 4 := by
    rw [Matrix.qreal_diagonal, Matrix.det_diagonal, Fintype.prod_prod_type,
      ← Finset.prod_pow]
    simp
  rw [det, Matrix.qdet_def, h, pow_mul _ 2 2, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs, Finset.abs_prod]

theorem det_scalar (d : ℝ) : (scalar d).det = |d| := by
  simp [scalar_eq_diagonal, det_diagonal]

theorem det_weight (A : QHerm ι) (w : ι → ℝ) :
    (A.weight w).det = (∏ i, w i) ^ 2 * A.det := by
  classical
  rw [weight_eq_cong, det_cong, ← det, det_diagonal, ← Finset.abs_prod, sq_abs]

end OAI.NumberTheory.BSD.QHerm

open OAI.NumberTheory.BSD in
theorem Matrix.qdet_smul (r : ℝ) (A : Matrix ι ι ℍ) :
    (r • A).qdet = |r| ^ Fintype.card ι * A.qdet := by
  classical
  rw [show r • A = (QHerm.diagonal (fun _ => r)).m * A by simp [QHerm.diagonal_const],
    qdet_mul, ← QHerm.det, QHerm.det_diagonal]
  simp

namespace OAI.NumberTheory.BSD.QHerm

theorem det_smul (r : ℝ) (A : QHerm ι) :
    (r • A).det = |r| ^ Fintype.card ι * A.det :=
  Matrix.qdet_smul r A.m

variable {A : QHerm ι}

theorem det_pos_iff [DecidableEq ι] : 0 < A.det ↔ IsUnit A.m :=
  Matrix.qdet_pos_iff

theorem PD.det_pos (ha : A.PD) : 0 < A.det := by
  classical
  exact det_pos_iff.mpr ha.isUnit

theorem pd_iff_nonneg_det_pos : A.PD ↔ 0 ≤ A ∧ 0 < A.det := by
  classical
  refine ⟨fun ha => ⟨ha.nonneg, ha.det_pos⟩, ?_⟩
  rintro ⟨ha, hd⟩ x hx
  refine (nonneg_iff.mp ha x).lt_of_ne ?_
  intro h
  let y := Ring.inverse A.m * x
  have hy : A.m * y = x := by
    rw [show y = _ from rfl, ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ (det_pos_iff.mp hd),
      Matrix.one_mul]
  have hn : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  let r := -(A.eval y + 1) / ‖x‖ ^ 2
  have hr : r * ‖x‖ ^ 2 = -(A.eval y + 1) := div_mul_cancel₀ _ hn.ne'
  have hh := nonneg_iff.mp ha (r • x + y)
  rw [eval_add_vec, hy, real_inner_smul_left, real_inner_self_eq_norm_sq, hr,
    eval_smul_vec, ← h, mul_zero] at hh
  linarith only [hh, nonneg_iff.mp ha y]

theorem det_add_smul_rankOne [DecidableEq ι] (ha : IsUnit A.m) (t : ℝ) (x : QCol ι) :
    (A + t • rankOne x).det = A.det * |1 + t * (A⁻¹).eval x| := by
  let y := t • ((A⁻¹).m * x)
  have h : (A + t • rankOne x).m = A.m * (1 + y * xᴴ) := by
    rw [add_m, smul_m, rankOne_m, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    unfold y
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc A.m, inv_m,
      Ring.mul_inverse_cancel _ ha, Matrix.one_mul]
  have h' : 1 + xᴴ * y = (scalar (1 + t * (A⁻¹).eval x)).m := by
    unfold y
    rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    ext ⟨⟩ ⟨⟩ : 1
    simp [coe_eval, Quaternion.coe_mul_eq_smul]
  rw [det, h, Matrix.qdet_mul, Matrix.qdet_one_add_mul_comm, h',
    ← det, ← det, det_scalar]

theorem PD.det_add_smul_rankOne [DecidableEq ι] (ha : A.PD) (t : ℝ) (x : QCol ι) :
    (A + t • rankOne x).det = A.det * |1 + t * (A⁻¹).eval x| :=
  QHerm.det_add_smul_rankOne ha.isUnit t x

end OAI.NumberTheory.BSD.QHerm
