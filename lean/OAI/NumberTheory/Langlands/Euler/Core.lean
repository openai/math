module

public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Operations on Euler polynomials and their dual symbols

A finite-width tester Euler polynomial belongs to `MvPolynomial σ k`, where
`σ` is the set of coordinates (label / price) and typically `k = ℂ`.
We also use this ring for symbols of constant-coefficient differential
operators acting on such polynomials.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {k σ τ : Type*} [CommSemiring k]

open scoped IsMulCommutative in
/-- Commuting families induce algebra maps from the polynomial ring. -/
theorem exists_aeval_commute {A : Type*} [Semiring A] [Algebra k A]
    (f : σ → A) (h : ∀ i j, Commute (f i) (f j)) :
    ∃ F : MvPolynomial σ k →ₐ[k] A, ∀ i, F (X i) = f i := by
  let B := Algebra.adjoin k (Set.range f)
  have : IsMulCommutative B :=
    Algebra.isMulCommutative_adjoin k (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact h i j)
  let g : σ → B := fun i => ⟨f i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨B.val.comp (aeval g), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

lemma pderiv_comm (i j : σ) (p : MvPolynomial σ k) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  ext m
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    Finsupp.single_eq_of_ne h.symm, add_zero, add_zero, mul_right_comm]

theorem exists_diff :
    ∃ d : MvPolynomial σ k →ₐ[k] Module.End k (MvPolynomial σ k),
      ∀ i, d (X i) = (pderiv i).toLinearMap := by
  refine exists_aeval_commute _ fun i j => LinearMap.ext fun p => pderiv_comm i j p

/-- Action by constant-coefficient differential operators, as an algebra hom. -/
def diff : MvPolynomial σ k →ₐ[k] Module.End k (MvPolynomial σ k) :=
  exists_diff.choose

lemma diff_mul (A B p : MvPolynomial σ k) : diff (A * B) p = diff A (diff B p) := by
  rw [map_mul, Module.End.mul_apply]

lemma diff_comm (A B p : MvPolynomial σ k) : diff A (diff B p) = diff B (diff A p) := by
  rw [← diff_mul, mul_comm, diff_mul]

@[simp]
lemma diff_C (c : k) (p : MvPolynomial σ k) : diff (C c) p = c • p := by
  change diff (algebraMap k _ c) p = _
  rw [AlgHom.commutes]
  rfl

@[simp]
lemma diff_X (i : σ) (p : MvPolynomial σ k) : diff (X i) p = pderiv i p := by
  rw [diff, exists_diff.choose_spec]
  rfl

/-- Unit axis vector, without requiring a `DecidableEq` instance in applications. -/
def axis (i : σ) : σ → k :=
  letI := Classical.decEq σ; Pi.single i 1

lemma axis_eq_single [DecidableEq σ] (i : σ) : axis (k := k) i = Pi.single i 1 := by
  unfold axis
  congr!

lemma sum_smul_axis [Fintype σ] (v : σ → k) : ∑ i, v i • axis i = v := by
  classical
  ext i
  simp [Finset.sum_apply, axis_eq_single, Pi.single_apply]

lemma map_axis_expansion [Fintype σ] {E : Type*} [AddCommMonoid E] [Module k E]
    (L : (σ → k) →ₗ[k] E) (v : σ → k) :
    ∑ i, v i • L (axis i) = L v := by
  simp only [← map_smul, ← map_sum, sum_smul_axis]

section
variable {E : Type*} [AddCommMonoid E] [Module k E]

/-- Linear map with prescribed values on the coordinate axes. -/
def columns [Finite σ] (f : σ → E) : (σ → k) →ₗ[k] E where
  toFun v := letI := Fintype.ofFinite σ; ∑ i, v i • f i
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

lemma columns_apply [Fintype σ] (f : σ → E) (v : σ → k) :
    columns f v = ∑ i, v i • f i := by
  simp only [columns, LinearMap.coe_mk, AddHom.coe_mk]
  congr!

@[simp]
lemma columns_axis [Finite σ] (f : σ → E) (i : σ) :
    columns f (axis (k := k) i) = f i := by
  classical
  let := Fintype.ofFinite σ
  simp [axis_eq_single, columns_apply, Pi.single_apply]

lemma linearMap_ext [Finite σ] {L L' : (σ → k) →ₗ[k] E}
    (h : ∀ i, L (axis i) = L' (axis i)) : L = L' := by
  let := Fintype.ofFinite σ
  refine LinearMap.ext fun v => ?_
  rw [← map_axis_expansion L v, ← map_axis_expansion L' v]
  simp_rw [h]

end

/-- Symbol for differentiation in the given direction. -/
def dir [Finite σ] : (σ → k) →ₗ[k] MvPolynomial σ k :=
  columns X

lemma dir_apply [Fintype σ] (v : σ → k) : dir v = ∑ i, v i • X i :=
  columns_apply X v

@[simp]
lemma dir_axis [Finite σ] (i : σ) : dir (axis i) = (X i : MvPolynomial σ k) :=
  columns_axis X i

/-- Pullback of an Euler polynomial along `y ↦ x + L y`. -/
def pull [Finite σ] (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k)) :
    MvPolynomial τ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => C (x i) + dir fun j => L (axis j) i

/-- Pushforward of differential symbols along `L`. -/
def pushDir [Finite τ] (L : (σ → k) →ₗ[k] (τ → k)) :
    MvPolynomial σ k →ₐ[k] MvPolynomial τ k :=
  aeval fun j => dir (L (axis j))

/-- Translate an Euler polynomial: pullback along `y ↦ x + y`. -/
def shiftBy (x : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => C (x i) + X i

/-- Restrict a polynomial to a (possibly constant) affine line: pullback along
`t ↦ x + t • v`. -/
def line (x v : σ → k) : MvPolynomial σ k →ₐ[k] Polynomial k :=
  aeval fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X

@[simp]
lemma pull_C [Finite σ] (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k)) (c : k) :
    pull x L (C c) = C c :=
  (pull x L).commutes c

@[simp]
lemma pull_X [Finite σ] (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k)) (i : τ) :
    pull x L (X i) = C (x i) + dir fun j => L (axis j) i :=
  aeval_X ..

@[simp]
lemma pushDir_C [Finite τ] (L : (σ → k) →ₗ[k] (τ → k)) (c : k) :
    pushDir L (C c) = C c :=
  (pushDir L).commutes c

@[simp]
lemma pushDir_X [Finite τ] (L : (σ → k) →ₗ[k] (τ → k)) (i : σ) :
    pushDir L (X i) = dir (L (axis i)) :=
  aeval_X ..

@[simp]
lemma shiftBy_C (x : σ → k) (c : k) :
    shiftBy x (C c) = C c :=
  (shiftBy x).commutes c

@[simp]
lemma shiftBy_X (x : σ → k) (i : σ) :
    shiftBy x (X i) = C (x i) + X i :=
  aeval_X ..

@[simp]
lemma line_C (x v : σ → k) (c : k) :
    line x v (C c) = Polynomial.C c :=
  (line x v).commutes c

@[simp]
lemma line_X (x v : σ → k) (i : σ) :
    line x v (X i) = Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X :=
  aeval_X ..

@[simp]
lemma pushDir_dir [Finite σ] [Finite τ] (L : (σ → k) →ₗ[k] (τ → k)) (v : σ → k) :
    pushDir L (dir v) = dir (L v) := by
  let := Fintype.ofFinite σ
  rw [dir_apply, map_sum]
  simp only [map_smul, pushDir_X]
  simp only [← map_smul dir, ← map_sum dir, map_axis_expansion]

lemma eval_smul (y : σ → k) (c : k) (p : MvPolynomial σ k) :
    eval y (c • p) = c • eval y p :=
  map_smul (aeval y) c p

@[simp]
lemma eval_shiftBy (x y : σ → k) (p : MvPolynomial σ k) :
    eval y (shiftBy x p) = eval (x + y) p := by
  rw [← aeval_eq_eval, shiftBy, comp_aeval_apply]
  simp only [aeval_eq_eval, map_add, eval_C, eval_X, ← Pi.add_def]

@[simp]
lemma eval_line (x v : σ → k) (p : MvPolynomial σ k) (t : k) :
    (line x v p).eval t = eval (x + t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm (v i) t]

@[simp]
lemma eval_pull [Finite σ] (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k))
    (p : MvPolynomial τ k) (y : σ → k) :
    eval y (pull x L p) = eval (x + L y) p := by
  let := Fintype.ofFinite σ
  rw [← aeval_eq_eval, pull, comp_aeval_apply, aeval_eq_eval]
  simp only [aeval_eq_eval, map_add, eval_C, dir_apply, map_sum, eval_smul, eval_X]
  rw [← map_axis_expansion L y, Pi.add_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end OAI.NumberTheory.Langlands.Euler
