module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Coord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Blocks

/-! Two complex wires, in tensor (sum index) notation. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Matrix
open scoped ComplexConjugate

namespace SqMat

variable {K : Type*} [Field K] {α : Type*} [Fintype α] [DecidableEq α]
  {g : Matrix α α K}

theorem unit_iff : IsUnit g ↔ g.det ≠ 0 :=
  g.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero

theorem det (h : IsUnit g) : g.det ≠ 0 := unit_iff.mp h

theorem inv_mul (h : IsUnit g) : g⁻¹ * g = 1 := g.nonsing_inv_mul (g.isUnit_iff_isUnit_det.mp h)

theorem mul_inv (h : IsUnit g) : g * g⁻¹ = 1 := g.mul_nonsing_inv (g.isUnit_iff_isUnit_det.mp h)

theorem unit_left {v} (h : v * g = 1) : IsUnit g :=
  unit_iff.mpr (det_ne_zero_of_left_inverse h)

theorem inv (h : IsUnit g) : IsUnit g⁻¹ := unit_left (mul_inv h)

theorem inv_inv (h : IsUnit g) : g⁻¹⁻¹ = g := inv_eq_left_inv (mul_inv h)

theorem diag_inv {v : α → K} (h : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) :=
  inv_eq_left_inv (by rw [diagonal_mul_diagonal]; ext i j; simp [diagonal_apply,one_apply,h])

theorem diag_unit {v : α → K} (h : ∀ i, v i ≠ 0) :
    IsUnit (diagonal v) := by
  rw [unit_iff, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h i

end SqMat

theorem labels_det {α : Type*} [Fintype α] [DecidableEq α]
    {g : Matrix α α ℂ} (h : IsUnit g) : (labels g).det ≠ 0 :=
  SqMat.det (labels_isUnit h)

theorem rMul_det {z : ℂ} (hz : z ≠ 0) : (rMul z).det ≠ 0 :=
  SqMat.det (rMul_isUnit hz)

theorem rConj_det : rConj.det ≠ 0 := SqMat.det rConj_isUnit

namespace Twin

abbrev P := Fin 2 ⊕ Fin 2
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

@[expose] def row (α : Type*) : α ⊕ α ≃ Fin 2 × α where
  toFun := Sum.elim (Prod.mk 0) (Prod.mk 1)
  invFun z := ![Sum.inl z.2, Sum.inr z.2] z.1
  left_inv x := by cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

variable {α : Type*}

@[simp] theorem row_l (x : α) : row α (.inl x) = (0,x) := rfl
@[simp] theorem row_r (x : α) : row α (.inr x) = (1,x) := rfl

@[simp] theorem row_zero (x : α) : (row α).symm (0,x) = .inl x := rfl
@[simp] theorem row_one (x : α) : (row α).symm (1,x) = .inr x := rfl

/-- Pair real form (sum indices). -/
@[expose] def mat (g : Two) : Matrix P P ℝ :=
  reindex (row _).symm (row _).symm (rMat g)

/-- Label action of a wire matrix on a pair (sum indices). -/
@[expose] def lab (g : Two) : Matrix P P ℝ :=
  reindex (row _).symm (row _).symm (labels g)

theorem lab_mat (g : Two) : lab g = mat g⁻¹ᵀ := rfl

theorem mat_blocks (g : Two) : mat g =
    fromBlocks (rMul (g 0 0)) (rMul (g 0 1)) (rMul (g 1 0)) (rMul (g 1 1)) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem mat_mul (g h : Two) : mat (g*h) = mat g * mat h := by
  simp only [mat, reindex_apply, submatrix_mul_equiv, rMat_mul]

theorem lab_mul (g h : Two) : lab (g*h) = lab g * lab h := by
  simp only [lab_mat, Matrix.mul_inv_rev, transpose_mul, mat_mul]

@[simp] theorem mat_one : mat 1 = 1 := by simp [mat,reindex_apply]

@[simp] theorem lab_one : lab 1 = 1 := by simp [lab_mat]

theorem mat_det {g : Two} (h : IsUnit g) : (mat g).det ≠ 0 := by
  rw [mat,det_reindex_self]; exact SqMat.det (rMat_isUnit h)

theorem lab_det {g : Two} (h : IsUnit g) : (lab g).det ≠ 0 := by
  rw [lab,det_reindex_self]; exact labels_det h

theorem mat_inv {g : Two} (h : IsUnit g) : mat g⁻¹ = (mat g)⁻¹ :=
  (inv_eq_left_inv (by rw [← mat_mul,SqMat.inv_mul h,mat_one])).symm

theorem lab_inv {g : Two} (h : IsUnit g) : lab g⁻¹ = (lab g)⁻¹ :=
  (inv_eq_left_inv (by rw [← lab_mul,SqMat.inv_mul h,lab_one])).symm

theorem mat_diag (v : Fin 2 → ℂ) :
    mat (diagonal v) = blockSum (rMul (v 0)) (rMul (v 1)) := by
  simp [mat_blocks,blockSum]

theorem lab_diag {v : Fin 2 → ℂ} (h : ∀ i, v i ≠ 0) :
    lab (diagonal v) = blockSum (rMul (v 0)⁻¹) (rMul (v 1)⁻¹) := by
  rw [lab_mat,SqMat.diag_inv h,diagonal_transpose,mat_diag]

@[expose] def U (z : ℂ) : Two := !![1,z;0,1]
@[expose] def L (z : ℂ) : Two := !![1,0;z,1]
@[expose] def cross : Two := !![0,1;1,0]

theorem U_eq (z : ℂ) : U z = 1 + single 0 1 z := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [U]

theorem L_eq (z : ℂ) : L z = 1 + single 1 0 z := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [L]

@[simp] theorem U_zero : U 0 = 1 := by simp [U_eq]
@[simp] theorem L_zero : L 0 = 1 := by simp [L_eq]

theorem U_add (z w : ℂ) : U (z+w) = U z * U w := by simp [U,add_comm]
theorem L_add (z w : ℂ) : L (z+w) = L z * L w := by simp [L]

@[simp] theorem U_det (z : ℂ) : (U z).det = 1 := by simp [U]
@[simp] theorem L_det (z : ℂ) : (L z).det = 1 := by simp [L]
@[simp] theorem cross_det : cross.det = -1 := by simp [cross]

theorem U_unit (z : ℂ) : IsUnit (U z) := by simp [SqMat.unit_iff]
theorem L_unit (z : ℂ) : IsUnit (L z) := by simp [SqMat.unit_iff]
theorem cross_unit : IsUnit cross := by simp [SqMat.unit_iff]

theorem cross_sq : cross * cross = 1 := by simp [cross, one_fin_two]

@[simp] theorem inv_U (z : ℂ) : (U z)⁻¹ = U (-z) :=
  inv_eq_left_inv (by rw [← U_add,neg_add_cancel,U_zero])

@[simp] theorem inv_L (z : ℂ) : (L z)⁻¹ = L (-z) :=
  inv_eq_left_inv (by rw [← L_add,neg_add_cancel,L_zero])

@[simp] theorem inv_cross : cross⁻¹ = cross := inv_eq_left_inv cross_sq

theorem transpose_U (z : ℂ) : (U z)ᵀ = L z := by simp [U_eq,L_eq]
theorem transpose_L (z : ℂ) : (L z)ᵀ = U z := by simp [U_eq,L_eq]
theorem transpose_cross : crossᵀ = cross := by
  ext i j : 2; fin_cases i <;> fin_cases j <;> rfl

theorem U_cross (z : ℂ) : U z * cross = cross * L z := by simp [U,L,cross]
theorem L_cross (z : ℂ) : L z * cross = cross * U z := by simp [U,L,cross]

theorem mat_U (z : ℂ) : mat (U z) = upperMatrix (rMul z) := by
  simp [mat_blocks,U,upperMatrix]

theorem mat_L (z : ℂ) : mat (L z) = shearMatrix (rMul z) := by
  simp [mat_blocks,L,shearMatrix]

theorem lab_U (z : ℂ) : lab (U z) = shearMatrix (rMul (-z)) := by
  rw [lab_mat,inv_U,transpose_U,mat_L]

theorem lab_L (z : ℂ) : lab (L z) = upperMatrix (rMul (-z)) := by
  rw [lab_mat,inv_L,transpose_L,mat_U]

theorem lab_cross : lab cross = mat cross := by rw [lab_mat,inv_cross,transpose_cross]

theorem mat_cross :
    mat cross = (1 : Matrix P P ℝ).submatrix (Equiv.sumComm ..).symm id := by
  rw [mat_blocks]
  ext i j
  cases i <;> cases j <;> simp [cross,one_apply]

theorem exchange :
    L (-1) * U 1 = cross * diagonal ![-1,1] * L 1 := by
  have d : (diagonal ![-1,1] : Two) = !![-1,0;0,1] := by
    ext i j : 2; fin_cases i <;> fin_cases j <;> simp
  simp [d,U,L,cross]

theorem mat_central (z : ℂ) (g : Two) :
    blockSum (rMul z) (rMul z) * mat g = mat g * blockSum (rMul z) (rMul z) := by
  simp [blockSum,mat_blocks,fromBlocks_multiply,← rMul_mul]
  simp [mul_comm z]

end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
