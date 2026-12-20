module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Defs
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Inverses and determinants

We use an *unsigned* quaternionic determinant, defined from the determinant
of the action on the real vector space of columns. For Hermitian forms we
will also use the clipped determinant, set to zero off the positive cone.

All inverses are set to zero for singular matrices (not pseudoinverses).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ : Type} [Finite ι]

namespace QMat

instance : Inv (QMat ι ι) := ⟨Ring.inverse⟩

variable {A B : QMat ι ι}

theorem inv_eq_zero_of_not_isUnit (h : ¬ IsUnit A) : A⁻¹ = 0 :=
  Ring.inverse_non_unit A h

theorem mul_inv (h : IsUnit A) : A * A⁻¹ = 1 := Ring.mul_inverse_cancel A h

theorem inv_mul (h : IsUnit A) : A⁻¹ * A = 1 := Ring.inverse_mul_cancel A h

theorem isUnit_iff_isFullCol : IsUnit A ↔ A.IsFullCol := by
  constructor
  · intro h x hx
    calc x = (A⁻¹ * A) * x := by rw [inv_mul h, one_mul]
         _ = 0 := by rw [mul_assoc, hx, mul_zero]
  · intro h
    have hi : Function.Injective (mulLinear A : QMat ι ι →ₗ[ℝ] QMat ι ι) := by
      intro X Y he
      change A * X = A * Y at he
      apply ext_col
      intro j
      apply h.injective
      rw [colMap_apply, colMap_apply, ← mul_assoc, ← mul_assoc, he]
    exact IsUnit.isUnit_iff_mulLeft_bijective.mpr
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

theorem IsFullCol.isUnit (h : A.IsFullCol) : IsUnit A :=
  isUnit_iff_isFullCol.mpr h

@[simp] theorem isUnit_adj : IsUnit A.adj ↔ IsUnit A := by
  constructor
  · intro h
    simpa using h.star
  · exact fun h => h.star

theorem isUnit_iff_isFullRow : IsUnit A ↔ A.IsFullRow := by
  rw [← isUnit_adj, isUnit_iff_isFullCol, isFullCol_adj]

theorem IsFullRow.isUnit (h : A.IsFullRow) : IsUnit A :=
  isUnit_iff_isFullRow.mpr h

theorem isUnit_of_mul_eq_one (h : A * B = 1) : IsUnit A := by
  rw [isUnit_iff_isFullRow]
  intro x hx
  calc x = x * (A * B) := by rw [h, mul_one]
       _ = 0 := by rw [← mul_assoc, hx, zero_mul]

theorem isUnit_of_mul_eq_one_left (h : B * A = 1) : IsUnit A := by
  rw [isUnit_iff_isFullCol]
  intro x hx
  calc x = (B * A) * x := by rw [h, one_mul]
       _ = 0 := by rw [mul_assoc, hx, mul_zero]

theorem inv_eq_of_mul_eq_one (h : A * B = 1) : A⁻¹ = B := by
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [h, mul_one]
       _ = B := by rw [← mul_assoc, inv_mul (isUnit_of_mul_eq_one h), one_mul]

theorem inv_eq_of_mul_eq_one_left (h : B * A = 1) : A⁻¹ = B := by
  calc A⁻¹ = (B * A) * A⁻¹ := by rw [h, one_mul]
       _ = B := by rw [mul_assoc, mul_inv (isUnit_of_mul_eq_one_left h), mul_one]

@[simp] theorem adj_inv (X : QMat ι ι) : X⁻¹.adj = X.adj⁻¹ := by
  by_cases h : IsUnit X
  · exact (inv_eq_of_mul_eq_one (by rw [← adj_mul, inv_mul h, adj_one])).symm
  rw [inv_eq_zero_of_not_isUnit h,
    inv_eq_zero_of_not_isUnit (mt isUnit_adj.mp h), adj_zero]

theorem inv_inv (h : IsUnit A) : A⁻¹⁻¹ = A :=
  inv_eq_of_mul_eq_one (inv_mul h)

theorem isUnit_inv (h : IsUnit A) : IsUnit A⁻¹ :=
  isUnit_of_mul_eq_one (inv_mul h)

/-- Determinant: fourth root of absolute determinant on real column space. -/
def gdet {γ : Type} [Finite γ] (X : QMat γ γ) : ℝ :=
  √(√(|LinearMap.det X.colMap|))

theorem gdet_nonneg (X : QMat ι ι) : 0 ≤ X.gdet :=
  Real.sqrt_nonneg _

theorem gdet_pos : 0 < A.gdet ↔ IsUnit A := by
  rw [gdet, Real.sqrt_pos, Real.sqrt_pos, abs_pos, ← isUnit_iff_ne_zero,
    ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot, isUnit_iff_isFullCol, isFullCol_iff_injective]

theorem gdet_eq_zero : A.gdet = 0 ↔ ¬ IsUnit A := by
  rw [← gdet_pos]
  exact ⟨fun h h' => h'.ne' h, fun h => le_antisymm (not_lt.mp h) A.gdet_nonneg⟩

@[simp] theorem gdet_one : (1 : QMat ι ι).gdet = 1 := by
  have h : (1 : QMat ι ι).colMap = 1 := LinearMap.ext fun _ => one_mul _
  simp [gdet, h]

theorem gdet_mul (X Y : QMat ι ι) : (X * Y).gdet = X.gdet * Y.gdet := by
  have h : (X * Y).colMap = X.colMap.comp Y.colMap :=
    LinearMap.ext fun _ => mul_assoc ..
  rw [gdet, h, LinearMap.det_comp, abs_mul, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_mul (Real.sqrt_nonneg _)]
  rfl

end QMat

namespace HMat

instance : Inv (HMat ι) := ⟨fun A => ⟨A.mat⁻¹, by simp⟩⟩

@[simp] theorem mat_inv (A : HMat ι) : A⁻¹.mat = A.mat⁻¹ := rfl

/-- Schur complement (pivot on the left). -/
def schur (A : HMat ι) (B : QMat ι κ) (C : HMat κ) : HMat κ :=
  C - A⁻¹.pull B

/-- Unsigned determinant. -/
def det (A : HMat ι) : ℝ := A.mat.gdet

theorem det_nonneg (A : HMat ι) : 0 ≤ A.det := A.mat.gdet_nonneg

theorem det_pos {A : HMat ι} : 0 < A.det ↔ IsUnit A.mat := QMat.gdet_pos

@[simp] theorem det_one : (1 : HMat ι).det = 1 := QMat.gdet_one

open scoped Classical in
/-- Clipped determinant, set to zero unless positive definite. -/
def detP (A : HMat ι) : ℝ := if A.PosDef then A.det else 0

theorem detP_nonneg (A : HMat ι) : 0 ≤ A.detP := by
  rw [detP]; split
  · exact A.det_nonneg
  · exact le_rfl

theorem detP_of_not_posDef {A : HMat ι} (h : ¬ A.PosDef) : A.detP = 0 := by
  simp [detP, h]

theorem PosDef.detP_eq {A : HMat ι} (h : A.PosDef) : A.detP = A.det := by
  simp [detP, h]

section Positive

variable {A : HMat ι}

theorem PosDef.isUnit (h : A.PosDef) : IsUnit A.mat := by
  rw [QMat.isUnit_iff_isFullCol]
  intro x hx
  by_contra hne
  apply (h hne).ne'
  rw [quad, QMat.mul_assoc, hx, QMat.mul_zero, QMat.tr_zero]

theorem PosDef.mul_inv (h : A.PosDef) : A.mat * A⁻¹.mat = 1 :=
  QMat.mul_inv h.isUnit

theorem PosDef.inv_mul (h : A.PosDef) : A⁻¹.mat * A.mat = 1 :=
  QMat.inv_mul h.isUnit

theorem PosDef.inv_inv (h : A.PosDef) : A⁻¹⁻¹ = A :=
  ext (QMat.inv_inv h.isUnit)

theorem PosDef.det_pos (h : A.PosDef) : 0 < A.det :=
  HMat.det_pos.mpr h.isUnit

@[simp] theorem detP_pos : 0 < A.detP ↔ A.PosDef := by
  by_cases h : A.PosDef
  · simp [h.detP_eq, h, h.det_pos]
  · simp [detP_of_not_posDef h, h]

@[simp] theorem detP_eq_zero : A.detP = 0 ↔ ¬ A.PosDef :=
  ⟨fun h h' => (detP_pos.mpr h').ne' h, detP_of_not_posDef⟩

end Positive
end HMat

/-- Gram determinant of the columns. -/
def QMat.vol (X : QMat κ ι) : ℝ := X.sq.det

theorem QMat.vol_nonneg (X : QMat κ ι) : 0 ≤ X.vol := X.sq.det_nonneg

end OAI.NumberTheory.BSD.RADCOM
