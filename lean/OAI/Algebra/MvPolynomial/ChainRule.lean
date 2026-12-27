module

public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Applying a derivation to a polynomial

The partial derivatives give the chain rule for derivations with values in any module.
This includes the case of derivations with values in an ideal.
-/

public section

namespace OAI.Algebra.MvPolynomial

open _root_.MvPolynomial

variable {ι R S M : Type*} [Fintype ι] [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Apply a derivation to a polynomial evaluated at elements of an algebra. -/
theorem derivation_aeval [CommSemiring S] [Algebra R S] [Module S M] [IsScalarTower R S M]
    (D : Derivation R S M) (x : ι → S) (p : MvPolynomial ι R) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) • D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, aeval_X, pderiv_X, hp,
      add_smul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.smul_sum, mul_smul]

/-- Compute a polynomial derivation from its values on the variables. -/
theorem derivation_apply [Module (MvPolynomial ι R) M] [IsScalarTower R (MvPolynomial ι R) M]
    (D : Derivation R (MvPolynomial ι R) M) (p : MvPolynomial ι R) :
    D p = ∑ i, pderiv i p • D (X i) := by
  simpa only [aeval_X_left_apply] using derivation_aeval D X p

/-- Directional derivative of `p` at `x` in the direction `v`. -/
noncomputable def evalDirectionalDeriv (p : MvPolynomial ι R) (x v : ι → R) : R :=
  ∑ i, eval x (pderiv i p) * v i

theorem evalDirectionalDeriv_eq_sum (p : MvPolynomial ι R) (x v : ι → R) :
    evalDirectionalDeriv p x v = ∑ i, eval x (pderiv i p) * v i := by rfl

theorem evalDirectionalDeriv_map [CommSemiring S] (p : MvPolynomial ι R) (f : R →+* S)
    (x v : ι → R) :
    evalDirectionalDeriv (map f p) (f ∘ x) (f ∘ v) = f (evalDirectionalDeriv p x v) := by
  simp only [evalDirectionalDeriv, pderiv_map, eval_map, Function.comp_apply, map_sum, map_mul,
    eval₂_comp]

end OAI.Algebra.MvPolynomial
