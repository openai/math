module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
# Schur complements of quaternionic Hermitian matrices, basic identities

Two maps mark the eliminated and retained indices, respectively. Neither
map must be injective (but of course repeated eliminated rows keep their
block from being positive definite).

`schur` uses the Hermitian inverse, i.e. zero off the units. This file
concerns identities valid without regularity assumptions. The positive
definite case and determinant identities are separate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

open Matrix Sum Function

namespace OAI.NumberTheory.BSD.QHerm

variable {ι κ η κ' η' : Type*}

/-- Schur complement. The map to the block to eliminate comes FIRST. -/
def schur [Fintype κ] (A : QHerm ι) (f : κ → ι) (g : η → ι) : QHerm η := by
  classical exact A.submatrix g - (A.submatrix f)⁻¹.cong (A.off g f)

section
variable [Fintype κ] [DecidableEq κ]

theorem schur_eq (A : QHerm ι) (f : κ → ι) (g : η → ι) :
    A.schur f g = A.submatrix g - (A.submatrix f)⁻¹.cong (A.off g f) := by
  unfold schur
  congr
  exact Subsingleton.elim ..

theorem schur_m (A : QHerm ι) (f : κ → ι) (g : η → ι) :
    (A.schur f g).m = (A.submatrix g).m - A.off g f * (A.submatrix f)⁻¹.m * A.off f g := by
  rw [schur_eq, sub_m, cong_m, off_conjTranspose]


theorem off_schur (A : QHerm ι) (f : κ → ι) (g : η → ι) (h : κ' → η) (k : η' → η) :
    (A.schur f g).off h k =
      A.off (g ∘ h) (g ∘ k) - A.off (g ∘ h) f * (A.submatrix f)⁻¹.m * A.off f (g ∘ k) := by
  unfold off
  rw [schur_m, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
    Matrix.submatrix_mul _ _ _ id _ bijective_id,
    Matrix.submatrix_mul _ _ _ id _ bijective_id]
  rfl

theorem schur_block_inl (A : QHerm κ) (B : Matrix κ η ℍ) (C : QHerm η) :
    (A.block B C).schur inl inr = C - A⁻¹.cong Bᴴ := by
  rw [schur_eq]
  rfl

theorem schur_block_inr (A : QHerm η) (B : Matrix η κ ℍ) (C : QHerm κ) :
    (A.block B C).schur inr inl = A - C⁻¹.cong B := by
  rw [schur_eq]
  rfl

end

section
variable [Fintype κ]

theorem submatrix_schur (A : QHerm ι) (f : κ → ι) (g : η → ι) (h : η' → η) :
    (A.schur f g).submatrix h = A.schur f (g ∘ h) := by
  classical
  apply ext
  rw [schur_m A f (g ∘ h)]
  exact off_schur ..

theorem schur_submatrix (A : QHerm ι) (u : κ' → ι) (f : κ → κ') (g : η → κ') :
    (A.submatrix u).schur f g = A.schur (u ∘ f) (u ∘ g) := rfl

theorem schur_of_zero (A : QHerm ι) {f : κ → ι} {g : η → ι} (hz : A.off g f = 0) :
    A.schur f g = A.submatrix g := by
  classical
  apply ext
  rw [schur_m, hz, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

theorem schur_empty [IsEmpty κ] (A : QHerm ι) (f : κ → ι) (g : η → ι) :
    A.schur f g = A.submatrix g :=
  schur_of_zero _ (Matrix.ext fun _ j => isEmptyElim j)

theorem schur_add (A B : QHerm ι) {f : κ → ι} {g : η → ι}
    (hz : B.submatrix f = 0) (hz' : B.off g f = 0) :
    (A + B).schur f g = A.schur f g + B.submatrix g := by
  classical
  rw [schur_eq, schur_eq]
  change (A.submatrix g + B.submatrix g) -
    (A.submatrix f + B.submatrix f)⁻¹.cong (A.off g f + B.off g f) = _
  rw [hz, hz', add_zero, add_zero]
  abel

end

private theorem map_ringInverse' {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (x : R) :
    e (Ring.inverse x) = Ring.inverse (e x) := by
  by_cases h : IsUnit x
  · apply (h.map e).mul_left_cancel
    rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one, Ring.mul_inverse_cancel _ (h.map e)]
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ ((isUnit_map_iff e x).not.mpr h), map_zero]


section
variable [Fintype κ] [Fintype κ']

theorem submatrix_inv_bijective [DecidableEq κ] [DecidableEq κ'] (A : QHerm κ)
    {e : κ' → κ} (he : Bijective e) :
    A⁻¹.submatrix e = (A.submatrix e)⁻¹ := by
  apply ext
  exact map_ringInverse' (Matrix.reindexRingEquiv _ (Equiv.ofBijective e he).symm) A.m

theorem schur_comp_bijective (A : QHerm ι) (f : κ → ι) (g : η → ι)
    {e : κ' → κ} (he : Bijective e) :
    A.schur (f ∘ e) g = A.schur f g := by
  classical
  apply ext
  rw [schur_m, schur_m]
  change _ - (A.off g f).submatrix id e * ((A.submatrix f).submatrix e)⁻¹.m *
    (A.off f g).submatrix e id = _
  rw [← submatrix_inv_bijective _ he, submatrix_m (A := _⁻¹), ← Matrix.submatrix_mul _ _ _ _ _ he,
    ← Matrix.submatrix_mul _ _ _ _ _ he]
  rfl

end

end OAI.NumberTheory.BSD.QHerm
