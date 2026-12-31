module

public import OAI.NumberTheory.Langlands.Euler.Core
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Chain rule for differential operators on Euler polynomials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {k σ τ ι : Type*} [CommSemiring k]

section Direction

lemma diff_dir_eq_sum [Fintype σ] (v : σ → k) (p : MvPolynomial σ k) :
    diff (dir v) p = ∑ i, v i • pderiv i p := by
  simp only [dir_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, diff_X]

variable [Finite σ]

@[simp]
lemma diff_dir_X (v : σ → k) (i : σ) :
    diff (dir v) (X i) = C (v i) := by
  classical
  let := Fintype.ofFinite σ
  simp [diff_dir_eq_sum, Pi.single_apply, Algebra.smul_def]

@[simp]
lemma diff_dir_C (v : σ → k) (c : k) :
    diff (dir v) (C c) = 0 := by
  let := Fintype.ofFinite σ
  simp [diff_dir_eq_sum]

lemma diff_dir_mul (v : σ → k) (p q : MvPolynomial σ k) :
    diff (dir v) (p * q) = diff (dir v) p * q + p * diff (dir v) q := by
  let := Fintype.ofFinite σ
  rw [diff_dir_eq_sum, diff_dir_eq_sum, diff_dir_eq_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul, smul_add, smul_mul_assoc, mul_smul_comm]

end Direction

@[simp]
lemma pderiv_dir [Finite σ] (i : σ) (v : σ → k) :
    pderiv i (dir v) = C (v i) := by
  classical
  let := Fintype.ofFinite σ
  simp [dir_apply, Pi.single_apply, Algebra.smul_def]

section Chain
variable [Finite σ] [Finite τ]

lemma pderiv_pull (i : σ) (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k)) (p : MvPolynomial τ k) :
    pderiv i (pull x L p) = pull x L (diff (dir (L (axis i))) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, hp, diff_dir_mul]
    simp only [diff_dir_X, map_add, map_mul, pull_X, pderiv_C, pderiv_dir, zero_add, pull_C]

/-- Differentiating an affine pullback amounts to applying the pushed symbol. -/
theorem diff_pull (A : MvPolynomial σ k) (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k))
    (p : MvPolynomial τ k) :
    diff A (pull x L p) = pull x L (diff (pushDir L A) p) := by
  induction A using MvPolynomial.induction_on generalizing p with
  | C c => simp
  | add A B hA hB => simp only [map_add, LinearMap.add_apply, hA, hB]
  | mul_X A i h => rw [diff_mul, diff_X, pderiv_pull, h, map_mul, pushDir_X, diff_mul]

end Chain

/-- Restriction/differentiation chain rule for lines. -/
theorem derivative_line [Finite σ] (x v : σ → k) (p : MvPolynomial σ k) :
    Polynomial.derivative (line x v p) = line x v (diff (dir v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i h =>
    rw [map_mul, Polynomial.derivative_mul, h, diff_dir_mul, diff_dir_X, map_add, map_mul,
      map_mul]
    simp [Polynomial.derivative_mul]

theorem iterate_derivative_line [Finite σ] (x v : σ → k) (p : MvPolynomial σ k) (n : ℕ) :
    (⇑Polynomial.derivative)^[n] (line x v p) = line x v (diff (dir v ^ n) p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_line, pow_succ', diff_mul]

@[simp]
lemma pushDir_id [Finite σ] :
    pushDir (LinearMap.id (M := σ → k)) = AlgHom.id k _ :=
  algHom_ext fun i => by simp

@[simp]
lemma pull_id [Finite σ] (x : σ → k) :
    pull x LinearMap.id = shiftBy x := by
  classical
  apply algHom_ext
  intro i
  have h : (fun j => axis (k := k) j i) = axis i := by
    ext j
    simp only [axis_eq_single, Pi.single_apply, eq_comm]
  simp [h]

@[simp]
lemma shiftBy_zero : shiftBy (0 : σ → k) = AlgHom.id k _ :=
  algHom_ext fun i => by simp

lemma shiftBy_add (x y : σ → k) (p : MvPolynomial σ k) :
    shiftBy (x + y) p = shiftBy y (shiftBy x p) := by
  have h : shiftBy (x + y) = (shiftBy y).comp (shiftBy x) :=
    algHom_ext fun i => by simp [add_assoc]
  rw [h, AlgHom.comp_apply]

lemma diff_shiftBy [Finite σ] (A : MvPolynomial σ k) (x : σ → k) (p : MvPolynomial σ k) :
    diff A (shiftBy x p) = shiftBy x (diff A p) := by
  rw [← pull_id, diff_pull, pushDir_id, AlgHom.id_apply]

lemma pushDir_comp [Finite τ] [Finite ι]
    (M : (τ → k) →ₗ[k] (ι → k)) (L : (σ → k) →ₗ[k] (τ → k)) (A : MvPolynomial σ k) :
    pushDir (M.comp L) A = pushDir M (pushDir L A) := by
  have h : pushDir (M.comp L) = (pushDir M).comp (pushDir L) :=
    algHom_ext fun i => by simp
  rw [h, AlgHom.comp_apply]

end OAI.NumberTheory.Langlands.Euler
