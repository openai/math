module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Segre recurrence

Elementary algebraic part of a projective bundle push formula: if `x`
satisfies an equation of degree `n+1` and lower power integrals vanish,
the series of its shifted moments is killed in positive degree by the
reversed equation polynomial.
-/

public section

open Finset PowerSeries

namespace OAI.Algebra.Langlands

variable {R S : Type*} [CommRing R] [CommRing S]

lemma segre_recursion
    (pull : R → S) (tr : S →+ R)
    (proj : ∀ r s, tr (pull r * s) = r * tr s)
    (x : S) (n : ℕ) (c : PowerSeries R)
    (small : ∀ i, i < n → tr (x^i) = 0)
    (bound : ∀ i, n+1 < i → coeff i c = 0)
    (rel : ∑ i ∈ range (n+2), pull (coeff i c) * x^(n+1-i) = 0) :
    c * mk (fun a => tr (x^(n+a))) = C (coeff 0 c * tr (x^n)) := by
  ext a
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  cases a with
  | zero => simp
  | succ b =>
    rw [coeff_C, ite_eq_right (Nat.succ_ne_zero b)]
    let f (i : ℕ) := coeff i c * tr (x^(n+(b+1-i)))
    let g (i : ℕ) := coeff i c * tr (x^(n+1-i+b))
    change ∑ i ∈ range (b+2), f i = 0
    have eq : ∑ i ∈ range (b+2), f i = ∑ i ∈ range (n+2), g i := by
      have e (i) (hi : i ∈ range (b+2)) (hi' : i ∈ range (n+2)) : f i = g i := by
        rw [mem_range] at hi hi'
        unfold f g
        rw [show n+(b+1-i)=n+1-i+b by omega]
      rcases le_total (b+2) (n+2) with h|h
      · rw [sum_congr rfl (fun i hi => e i hi (range_mono h hi))]
        apply sum_subset (range_mono h)
        intro i hi hi'
        rw [mem_range] at hi hi'
        rw [small _ (by omega), mul_zero]
      · rw [sum_congr rfl (fun i hi => (e i (range_mono h hi) hi).symm)]
        symm
        apply sum_subset (range_mono h)
        intro i hi hi'
        rw [mem_range] at hi hi'
        rw [bound i (by omega), zero_mul]
    rw [eq]
    simp_rw [g, ← proj, pow_add, ← mul_assoc]
    rw [← map_sum, ← sum_mul, rel, zero_mul, map_zero]

end OAI.Algebra.Langlands
