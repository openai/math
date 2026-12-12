module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharP.Defs
import OAI.RingTheory.AdditivePolynomial

/-!
# Additive polynomial test

Over an infinite field of characteristic `p` prime, suppose values of a
polynomial in finitely many variables add whenever the points add on some
specified coordinate subset. Then the polynomial is a linear combination
of `p`-power monomials in those coordinates.

Used for primitives of the Witt coalgebra in the proof of equivariant polarization.
Relies on the univariate additive polynomial theorem from LogResolution.
-/

namespace OAI.NumberTheory.ABC.Polar

open MvPolynomial OAI.RingTheory

variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]

/-- Each monomial in a polynomial satisfying the indicated additivity test
has support a singleton in the base and exponent a power of `p`. -/
public lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩

end OAI.NumberTheory.ABC.Polar
