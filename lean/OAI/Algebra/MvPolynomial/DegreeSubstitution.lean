module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Degree after substituting univariate polynomials

If each substituted polynomial has degree at most `n`, the resulting degree is at most
the original total degree times `n`. The coefficients may be mapped to another semiring.
-/

namespace OAI.Algebra.MvPolynomial

public section

open _root_.MvPolynomial

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] {g : ι → Polynomial S} {n : ℕ}

theorem natDegree_eval₂_le (φ : R →+* S) (hg : ∀ i, (g i).natDegree ≤ n)
    (p : MvPolynomial ι R) :
    (p.eval₂ (Polynomial.C.comp φ) g).natDegree ≤ p.totalDegree * n := by
  classical
  rw [eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (Nat.mul_le_mul_right n
    (le_totalDegree hd)))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le_of_le (d i) (hg i)

theorem natDegree_aeval_le [Algebra R S] (hg : ∀ i, (g i).natDegree ≤ n)
    (p : MvPolynomial ι R) :
    (aeval g p).natDegree ≤ p.totalDegree * n :=
  natDegree_eval₂_le (algebraMap R S) hg p

end

end OAI.Algebra.MvPolynomial
