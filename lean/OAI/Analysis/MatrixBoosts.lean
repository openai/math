module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-!
# Circular exponentials and two-dimensional boosts

The circular exponential of a complex matrix has Hermitian generator
`z • A + star (z • A)`. For the two-dimensional raising matrix this gives
an explicit hyperbolic boost with determinant one. Diagonal unitary matrices
rotate its phase.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open Matrix
open scoped ComplexConjugate

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Closed form exponential for an involution, via the two spectral projections. -/
lemma exp_smul_of_sq_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (x : A) (hx : x * x = 1) (t : ℝ) :
    NormedSpace.exp (t • x) = Real.cosh t • (1 : A) + Real.sinh t • x := by
  have spectral (u : A) (r : ℝ) (h : u * (t • x) = r • u) :
      u * NormedSpace.exp (t • x) = Real.exp r • u := by
    rw [Algebra.smul_def r] at h
    rw [Algebra.smul_def (Real.exp _), Real.exp_eq_exp_ℝ, NormedSpace.algebraMap_exp_comm]
    let := NormedAlgebra.restrictScalars ℚ ℝ A
    exact SemiconjBy.exp_right h
  have plus := spectral (1 + x) t (by rw [mul_smul_comm, add_mul, one_mul, hx, add_comm])
  have minus := spectral (1 - x) (-t) (by
    rw [mul_smul_comm, sub_mul, one_mul, hx, neg_smul, ← smul_neg, neg_sub])
  calc
    _ = ((1 : ℝ) / 2) • (((1 + x) + (1 - x)) * NormedSpace.exp (t • x)) := by
        rw [show 1 + x+(1 - x) = 1 + 1 by abel, add_mul, one_mul]
        module
    _ = _ := by rw [add_mul, plus, minus, Real.cosh_eq, Real.sinh_eq]; module

variable {X : Type*} [TopologicalSpace X]

section Swing
variable {ι : Type*}
local notation "Mι" => Matrix ι ι ℂ

/-- Velocity pair (directions corresponding to 1 and i). -/
def hermitianDirections (A : Mι) : Mι × Mι :=
  (A + star A, Complex.I • A + star (Complex.I • A))

lemma hermitianDirections_eval (A : Mι) (z : ℂ) :
    z.re • (hermitianDirections A).1 + z.im • (hermitianDirections A).2 = z • A + star (z • A) := by
  have h : z • A = z.re • A + z.im • (Complex.I • A) := by
    nth_rewrite 1 [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  simp only [hermitianDirections, smul_add, h, star_add, star_smul, star_trivial]
  exact add_add_add_comm _ _ _ _

variable [Fintype ι] [DecidableEq ι]

/-- Circular motion step driven by a raising matrix A. -/
def circularExponential (A : Mι) (δ : ℝ) (ζ : Circle) : Mιˣ :=
  (Matrix.isUnit_exp (δ • ((ζ : ℂ) • A + star ((ζ : ℂ) • A)))).unit

lemma val_circularExponential (A : Mι) (δ : ℝ) (ζ : Circle) :
    (circularExponential A δ ζ).val = NormedSpace.exp (δ • ((ζ : ℂ) • A + star ((ζ : ℂ) • A))) := rfl

lemma val_circularExponential_directions (A : Mι) (δ : ℝ) (ζ : Circle) :
    (circularExponential A δ ζ).val =
      NormedSpace.exp (δ • ((ζ : ℂ).re • (hermitianDirections A).1 + (ζ : ℂ).im • (hermitianDirections A).2)) := by
  rw [hermitianDirections_eval, val_circularExponential]

section
variable (A : Matrix ι ι ℂ)

lemma circularExponential_zero (ζ : Circle) : circularExponential A 0 ζ = 1 := by
  apply Units.ext
  rw [val_circularExponential, zero_smul, NormedSpace.exp_zero]
  rfl

lemma circularExponential_add (δ δ' : ℝ) (ζ : Circle) : circularExponential A (δ + δ') ζ = circularExponential A δ ζ * circularExponential A δ' ζ := by
  apply Units.ext
  rw [Units.val_mul, val_circularExponential, val_circularExponential, val_circularExponential,
    add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)]

lemma circularExponential_neg (δ : ℝ) (ζ : Circle) : circularExponential A (-δ) ζ = (circularExponential A δ ζ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← circularExponential_add, neg_add_cancel, circularExponential_zero])

end

open scoped Matrix.Norms.Operator in
lemma continuous_circularExponential {A : X → Mι} {δ : X → ℝ} {ζ : X → Circle}
    (hA : Continuous A) (hδ : Continuous δ) (hζ : Continuous ζ) :
    Continuous (fun x => circularExponential (A x) (δ x) (ζ x)) := by
  have hz : Continuous (fun x => (ζ x : ℂ) • A x) := by fun_prop
  have hv {d : X → ℝ} (hd : Continuous d) :
      Continuous (fun x => (circularExponential (A x) (d x) (ζ x)).val) :=
    NormedSpace.exp_continuous.comp (hd.smul (hz.add hz.star))
  refine Units.continuous_iff.mpr ⟨hv hδ, ?_⟩
  simp_rw [← circularExponential_neg]
  exact hv hδ.neg

end Swing

/-- Raising matrix (order of slots: higher, lower). -/
def raisingMatrix₂ : M := !![0,1;0,0]

/-- Hermitian velocity in direction `z`. -/
def boostDirection (z : ℂ) : M := !![0,z;conj z,0]

lemma boostDirection_eq (z : ℂ) :
    boostDirection z = z • raisingMatrix₂ + conj z • raisingMatrix₂ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [raisingMatrix₂, boostDirection]

lemma boostDirection_sq (ζ : Circle) : boostDirection ζ * boostDirection ζ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostDirection, Matrix.mul_apply, Fin.sum_univ_two, ← Circle.coe_inv_eq_conj]

/-- Boost by `δ` in direction `ζ`. -/
def boost (δ : ℝ) (ζ : Circle) : Mˣ := circularExponential raisingMatrix₂ δ ζ

lemma val_boost_eq_exp (δ : ℝ) (ζ : Circle) :
    (boost δ ζ).val = NormedSpace.exp (δ • boostDirection ζ) := by
  rw [boost, val_circularExponential, boostDirection_eq, star_smul]
  rfl

open scoped Matrix.Norms.Operator in
lemma val_boost (δ : ℝ) (ζ : Circle) :
    (boost δ ζ).val = !![(Real.cosh δ : ℂ), Real.sinh δ * (ζ : ℂ);
      Real.sinh δ * conj (ζ : ℂ), Real.cosh δ] := by
  have h : (boost δ ζ).val = Real.cosh δ • (1 : M) + Real.sinh δ • boostDirection ζ :=
    (val_boost_eq_exp δ ζ).trans (exp_smul_of_sq_eq_one _ (boostDirection_sq ζ) δ)
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boostDirection, Complex.real_smul]

lemma boost_det (δ : ℝ) (ζ : Circle) : (boost δ ζ).val.det = 1 := by
  rw [val_boost, Matrix.det_fin_two_of]
  have hζ : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by rw [← Circle.coe_inv_eq_conj]; simp
  rw [mul_mul_mul_comm _ (ζ : ℂ), hζ, mul_one, ← pow_two, ← pow_two]
  exact_mod_cast Real.cosh_sq_sub_sinh_sq δ

lemma boost_zero (ζ : Circle) : boost 0 ζ = 1 := circularExponential_zero ..

lemma boost_add (δ δ' : ℝ) (ζ : Circle) : boost (δ + δ') ζ = boost δ ζ * boost δ' ζ :=
  circularExponential_add ..

lemma boost_neg (δ : ℝ) (ζ : Circle) : boost (-δ) ζ = (boost δ ζ)⁻¹ :=
  circularExponential_neg ..

lemma continuous_boost {δ : X → ℝ} {ζ : X → Circle}
    (hδ : Continuous δ) (hζ : Continuous ζ) :
    Continuous (fun x => boost (δ x) (ζ x)) :=
  continuous_circularExponential continuous_const hδ hζ

/-- Diagonal matrix of two phase factors. -/
def diagonalPhases (a b : Circle) : Mˣ where
  val := diagonal ![(a : ℂ), (b : ℂ)]
  inv := diagonal ![(↑(a⁻¹) : ℂ), (↑(b⁻¹) : ℂ)]
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i; fin_cases i <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i; fin_cases i <;> simp

lemma val_diagonalPhases (a b : Circle) : (diagonalPhases a b).val = diagonal ![(a : ℂ), (b : ℂ)] := rfl

lemma val_diagonalPhases_eq_matrix (a b : Circle) : (diagonalPhases a b).val = !![(a : ℂ),0;0,(b : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma diagonalPhases_mul (a b c d : Circle) : diagonalPhases (a * c) (b * d) = diagonalPhases a b * diagonalPhases c d := by
  apply Units.ext
  rw [val_diagonalPhases, Units.val_mul, val_diagonalPhases, val_diagonalPhases, diagonal_mul_diagonal]
  congr 1
  ext i; fin_cases i <;> rfl

lemma diagonalPhases_one : diagonalPhases 1 1 = 1 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma diagonalPhases_inv (a b : Circle) : diagonalPhases a⁻¹ b⁻¹ = (diagonalPhases a b)⁻¹ := Units.ext rfl

lemma diagonalPhases_mul_boostDirection (a b : Circle) (ζ : Circle) :
    (diagonalPhases a b).val * boostDirection ζ = boostDirection (↑(a / b * ζ) : ℂ) * (diagonalPhases a b).val := by
  rw [val_diagonalPhases]
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [diagonal_mul, mul_diagonal] <;>
    simp [boostDirection, ← Circle.coe_inv_eq_conj] <;> field_simp

open scoped Matrix.Norms.Operator in
lemma diagonalPhases_mul_boost (a b : Circle) (δ : ℝ) (ζ : Circle) :
    diagonalPhases a b * boost δ ζ = boost δ (a / b * ζ) * diagonalPhases a b := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_boost_eq_exp, val_boost_eq_exp]
  have h :
      (diagonalPhases a b).val * (δ • boostDirection ζ) =
        (δ • boostDirection (↑(a / b * ζ) : ℂ)) * (diagonalPhases a b).val := by
    rw [mul_smul_comm, diagonalPhases_mul_boostDirection, smul_mul_assoc]
  exact SemiconjBy.exp_right h

/-- Diagonal-phase subgroup predicate. -/
def IsDiagonalPhase (g : Mˣ) : Prop := ∃ a b : Circle, g = diagonalPhases a b

end OAI.Analysis
