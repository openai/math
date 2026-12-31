module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Cube
public import Mathlib.NumberTheory.NumberField.EquivReindex
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Complex doubled cube
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open Matrix NumberField
open scoped Kronecker
namespace Stretch
variable {F : Type} [Field F] [NumberField F]
variable {m : Type} [Fintype m] [DecidableEq m]
local notation "S" => F →+* ℂ

def mix (σ : S) (y y' : m → F) : m → ℂ :=
  fun i ↦ σ (y i) + Complex.I * σ (y' i)

def unpack (a : m × (S) → ℤ) : m → F :=
  fun i ↦ ∑ σ, (a (i, σ) : F) * integralBasis F (equivReindex F σ)

omit [Fintype m] [DecidableEq m] in
lemma unpack_int (a : m × (S) → ℤ) (i : m) : IsIntegral ℤ (unpack a i) := by
  apply IsIntegral.sum
  intro σ _
  rw [integralBasis_apply]
  exact isIntegral_algebraMap.mul (RingOfIntegers.basis F _).property

lemma mix_unpack (a b : m × (S) → ℤ) (σ : S) (i : m) :
    mix σ (unpack a) (unpack b) i =
      ((fun k ↦ (a k : ℂ) + Complex.I * b k) ᵥ*
        ((1 : Matrix m m ℂ) ⊗ₖ basisMatrix F)) (i, σ) := by
  have he (τ : S) : basisMatrix F τ σ = σ (integralBasis F (equivReindex F τ)) := by
    simp [basisMatrix]
  simp [mix, unpack, vecMul, dotProduct, Fintype.sum_prod_type_right,
    Matrix.one_apply, he, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]

lemma double_cube (T : (S) → Matrix m m ℂ) (ht : ∀ σ, (T σ).det ≠ 0)
    (hd : Fintype.card m * Real.log ‖(basisMatrix F).det‖ +
      ∑ σ, Real.log ‖(T σ).det‖ < 0) :
    ∃ y y' : m → F, (y ≠ 0 ∨ y' ≠ 0) ∧
      (∀ i, IsIntegral ℤ (y i)) ∧
      (∀ i, IsIntegral ℤ (y' i)) ∧
      ∀ σ i, ‖(mix σ y y' ᵥ* T σ) i‖ ≤ 2 := by
  let B := (1 : Matrix m m ℂ) ⊗ₖ basisMatrix F
  let A := B * blockDiagonal T
  have bd : B.det = (basisMatrix F).det ^ Fintype.card m := by simp [B, det_kronecker]
  have hb : B.det ≠ 0 := bd.symm ▸ pow_ne_zero _ (det_of_basisMatrix_non_zero F)
  have ad : A.det = B.det * ∏ σ, (T σ).det := by rw [det_mul, det_blockDiagonal]
  have nz := Finset.prod_ne_zero_iff.mpr (fun σ (_ : σ ∈ Finset.univ) ↦ ht σ)
  have ha : A.det ≠ 0 := ad.symm ▸ mul_ne_zero hb nz
  have hlt : ‖A.det‖ < 1 := by
    apply (Real.log_neg_iff (norm_pos_iff.mpr ha)).mp
    rw [ad, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr nz),
      norm_prod, Real.log_prod (fun σ _ ↦ norm_ne_zero_iff.mpr (ht σ)),
      bd, norm_pow, Real.log_pow]
    exact hd
  obtain ⟨a, b, hz, h⟩ := complex_cube A ha hlt
  let z := fun i ↦ (a i : ℂ) + Complex.I * b i
  have e (i : m) (σ : S) : (z ᵥ* B) (i,σ) = mix σ (unpack a) (unpack b) i :=
    (mix_unpack ..).symm
  refine ⟨unpack a, unpack b, ?_, unpack_int _, unpack_int _, fun σ i ↦ ?_⟩
  · by_contra! hh
    apply hz
    apply vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hb))
    change z ᵥ* B = 0 ᵥ* B
    funext ⟨i,σ⟩
    rw [e, hh.1, hh.2]
    simp [mix]
  · have eqn : (z ᵥ* A) (i,σ) = (mix σ (unpack a) (unpack b) ᵥ* T σ) i := by
      unfold A
      rw [← vecMul_vecMul]
      change (∑ j, (z ᵥ* B) j * blockDiagonal T j (i,σ)) = ∑ j, _ * _
      simp [Fintype.sum_prod_type, blockDiagonal_apply, e]
    rw [← eqn]
    exact h _


omit [DecidableEq m] in
lemma mix_mul {n : Type} (A : Matrix m n F) (σ : S) (x y : m → F) :
    mix σ x y ᵥ* (A.map σ) = mix σ (x ᵥ* A) (y ᵥ* A) := by
  ext
  simp [mix, vecMul, dotProduct, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

omit [NumberField F] in
lemma split_mix {x y : F} {r : ℝ}
    (h : ∀ σ : S, ‖σ x + Complex.I * σ y‖ ≤ r) (σ : S) :
    ‖σ x‖ ≤ r ∧ ‖σ y‖ ≤ r := by
  have h' : ‖σ x - Complex.I * σ y‖ ≤ r := by
    rw [← RCLike.norm_conj]
    simpa using h ((starRingEnd ℂ).comp σ)
  constructor
  · have := (norm_add_le _ _).trans (add_le_add (h σ) h')
    rw [show (σ x + Complex.I * σ y) + (σ x - Complex.I * σ y) = 2 * σ x by ring,
      norm_mul] at this
    norm_num at this; linarith
  · have := (norm_sub_le _ _).trans (add_le_add (h σ) h')
    rw [show (σ x + Complex.I * σ y) - (σ x - Complex.I * σ y) =
      2 * Complex.I * σ y by ring, norm_mul, norm_mul] at this
    norm_num at this; linarith

end Stretch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
