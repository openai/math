module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Block

/-! Real labels for complex wires (Ad G.1). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

public section
noncomputable section

open Matrix

@[expose] def rMul (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.re, -z.im; z.im, z.re]

@[expose] def rMat {m n : Type*} (A : Matrix m n ℂ) : Matrix (m × Fin 2) (n × Fin 2) ℝ :=
  Matrix.of fun i j => rMul (A i.1 j.1) i.2 j.2

variable {m n o p : Type*}

@[simp] theorem rMul_zero : rMul 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rMul]

@[simp] theorem rMul_one : rMul 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rMul]

theorem rMul_add (x y : ℂ) : rMul (x+y) = rMul x + rMul y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rMul, add_comm]

theorem rMul_neg (x : ℂ) : rMul (-x) = -rMul x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rMul]

theorem rMul_smul (r : ℝ) (x : ℂ) : rMul (r • x) = r • rMul x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rMul]

theorem rMul_ofReal (r : ℝ) : rMul r = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa using rMul_smul r 1

theorem rMul_mul (x y : ℂ) : rMul (x*y) = rMul x * rMul y := by
  simp [rMul, sub_eq_add_neg, add_comm]

theorem rMul_sum (s : Finset m) (f : m → ℂ) :
    rMul (∑ i ∈ s, f i) = ∑ i ∈ s, rMul (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, rMul_add, ih]

theorem rMul_conj (x : ℂ) : rMul (starRingEnd ℂ x) = (rMul x)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rMul]

theorem rMul_inv (x : ℂ) (hx : x ≠ 0) : rMul x⁻¹ = (rMul x)⁻¹ := by
  apply Eq.symm
  apply inv_eq_left_inv
  rw [← rMul_mul, inv_mul_cancel₀ hx, rMul_one]

theorem rMat_apply (A : Matrix m n ℂ) (i j) :
    rMat A i j = rMul (A i.1 j.1) i.2 j.2 := rfl

@[simp] theorem rMat_zero : rMat (0 : Matrix m n ℂ) = 0 := by
  ext; simp [rMat_apply]

@[simp] theorem rMat_one [DecidableEq n] : rMat (1 : Matrix n n ℂ) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j <;> simp [rMat_apply, one_apply, h]

theorem rMat_add (A B : Matrix m n ℂ) : rMat (A+B) = rMat A + rMat B := by
  ext; simp [rMat_apply, rMul_add]

theorem rMat_neg (A : Matrix m n ℂ) : rMat (-A) = -rMat A := by
  ext; simp [rMat_apply, rMul_neg]

theorem rMat_smul (r : ℝ) (A : Matrix m n ℂ) : rMat (r • A) = r • rMat A := by
  ext; simp only [rMat_apply, Matrix.smul_apply, rMul_smul]

theorem rMat_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n o ℂ) :
    rMat (A*B) = rMat A * rMat B := by
  ext
  simp only [rMat_apply, Matrix.mul_apply, rMul_sum, Matrix.sum_apply, rMul_mul,
    Fintype.sum_prod_type]

theorem rMat_conjTranspose (A : Matrix m n ℂ) : rMat Aᴴ = (rMat A)ᵀ := by
  ext i j
  rw [transpose_apply, rMat_apply, rMat_apply, conjTranspose_apply]
  rw [show star (A j.1 i.1) = starRingEnd ℂ (A j.1 i.1) from rfl, rMul_conj, transpose_apply]

theorem rMat_submatrix (A : Matrix m n ℂ) (f : o → m) (g : p → n) :
    rMat (A.submatrix f g) = (rMat A).submatrix (Prod.map f id) (Prod.map g id) := rfl

theorem rMat_fromBlocks
    (A : Matrix m n ℂ) (B : Matrix m p ℂ)
    (C : Matrix o n ℂ) (D : Matrix o p ℂ) :
    rMat (fromBlocks A B C D) =
      (fromBlocks (rMat A) (rMat B) (rMat C) (rMat D)).submatrix
        (Equiv.sumProdDistrib m o _) (Equiv.sumProdDistrib n p _) := by
  ext ⟨i,_⟩ ⟨j,_⟩; cases i <;> cases j <;> rfl

section
variable [Fintype m] [DecidableEq m]

@[expose] def rMatHom : Matrix m m ℂ →+* Matrix (m × Fin 2) (m × Fin 2) ℝ where
  toFun := rMat
  map_zero' := rMat_zero
  map_add' := rMat_add
  map_one' := rMat_one
  map_mul' := rMat_mul

theorem rMat_isUnit {A : Matrix m m ℂ} (h : IsUnit A) : IsUnit (rMat A) :=
  h.map rMatHom

theorem rMat_inv (A : Matrix m m ℂ) (h : IsUnit A) : rMat A⁻¹ = (rMat A)⁻¹ := by
  apply Eq.symm
  apply inv_eq_left_inv
  rw [← rMat_mul, nonsing_inv_mul A ((A.isUnit_iff_isUnit_det).mp h), rMat_one]

end

section
variable [Fintype n] [DecidableEq n]

/-- Label transform for a complex-wire matrix.
Pairing = real part of complex bilinear pairing (no conjugate in transpose).
Underlying real coordinates ordered wire-first, then Re, Im. -/
@[expose] def labels (g : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℝ :=
  rMat g⁻¹ᵀ

@[simp] theorem labels_one : labels (1 : Matrix n n ℂ) = 1 := by simp [labels]

theorem labels_mul (g h : Matrix n n ℂ) : labels (g*h) = labels g * labels h := by
  unfold labels; rw [Matrix.mul_inv_rev, transpose_mul, rMat_mul]

@[expose] def labelsHom : Matrix n n ℂ →* Matrix (n × Fin 2) (n × Fin 2) ℝ where
  toFun := labels
  map_one' := labels_one
  map_mul' := labels_mul

theorem labels_isUnit {g : Matrix n n ℂ} (hg : IsUnit g) : IsUnit (labels g) :=
  hg.map labelsHom

theorem labels_inv {g : Matrix n n ℂ} (hg : IsUnit g) : labels g⁻¹ = (labels g)⁻¹ := by
  apply Eq.symm
  apply inv_eq_left_inv
  rw [← labels_mul, nonsing_inv_mul g ((g.isUnit_iff_isUnit_det).mp hg), labels_one]

variable [Fintype m] [DecidableEq m]

theorem labels_submatrix (g : Matrix n n ℂ) (e f : m ≃ n) :
    labels (g.submatrix e f) =
      (labels g).submatrix (e.prodCongr (Equiv.refl _)) (f.prodCongr (Equiv.refl _)) := by
  unfold labels
  rw [inv_submatrix_equiv]
  rfl

theorem labels_fromBlocks {g : Matrix m m ℂ} {h : Matrix n n ℂ}
    (hg : IsUnit g) (hh : IsUnit h) :
    labels (fromBlocks g 0 0 h) =
      (fromBlocks (labels g) 0 0 (labels h)).submatrix
        (Equiv.sumProdDistrib m n _) (Equiv.sumProdDistrib m n _) := by
  have hi : (fromBlocks g 0 0 h)⁻¹ = fromBlocks g⁻¹ 0 0 h⁻¹ := by
    apply inv_eq_left_inv
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      nonsing_inv_mul g ((g.isUnit_iff_isUnit_det).mp hg),
      nonsing_inv_mul h ((h.isUnit_iff_isUnit_det).mp hh), fromBlocks_one]
  unfold labels
  rw [hi, fromBlocks_transpose, transpose_zero, transpose_zero, rMat_fromBlocks, rMat_zero,
    rMat_zero]

theorem labels_lower (g : Matrix n m ℂ) :
    labels (fromBlocks 1 0 g 1) =
      (fromBlocks 1 (-(rMat gᵀ)) 0 1).submatrix
        (Equiv.sumProdDistrib m n _) (Equiv.sumProdDistrib m n _) := by
  have hi : (fromBlocks (1 : Matrix m m ℂ) 0 g (1 : Matrix n n ℂ))⁻¹ = fromBlocks 1 0 (-g) 1 := by
    apply inv_eq_left_inv
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      neg_add_cancel, fromBlocks_one]
  unfold labels
  rw [hi, fromBlocks_transpose, transpose_zero, transpose_neg, transpose_one, transpose_one,
    rMat_fromBlocks, rMat_zero, rMat_neg, rMat_one, rMat_one]

end

open scoped ComplexConjugate

theorem rMul_isUnit {z : ℂ} (h : z ≠ 0) : IsUnit (rMul z) :=
  IsUnit.of_mul_eq_one (rMul z⁻¹) (by rw [← rMul_mul, mul_inv_cancel₀ h, rMul_one])

@[expose] def rConj : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,-1]

theorem rConj_sq : rConj * rConj = 1 := by
  ext i j
  rw [rConj, diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp

theorem rConj_isUnit : IsUnit rConj := IsUnit.of_mul_eq_one _ rConj_sq

@[simp] theorem inv_rConj : rConj⁻¹ = rConj := inv_eq_left_inv rConj_sq

theorem rConj_mul_rMul (z : ℂ) :
    rConj * rMul z = rMul (conj z) * rConj := by
  ext i j
  rw [rConj, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [rMul]

theorem labels_unitary [Fintype n] [DecidableEq n]
    {g : Matrix n n ℂ} (hg : gᴴ * g = 1) :
    labels g = rMat (g.map conj) := by
  rw [labels, inv_eq_left_inv hg]
  rfl

theorem unitary_conj [Fintype n] [DecidableEq n]
    {g : Matrix n n ℂ} (hg : gᴴ * g = 1) :
    (g.map conj)ᴴ * g.map conj = 1 := by
  change (starRingEnd ℂ).mapMatrix gᴴ * (starRingEnd ℂ).mapMatrix g = _
  rw [← map_mul,hg,map_one]

end

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
