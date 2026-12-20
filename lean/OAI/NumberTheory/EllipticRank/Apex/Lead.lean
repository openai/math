module
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Finset

abbrev Weight (σ : Type) := (σ →₀ ℕ) →+ ℤ

variable {σ K : Type} [CommSemiring K]

/-- Polynomial has monomial as strict lowest-cost term with coefficient one. -/
structure Lead (w : Weight σ) (p : MvPolynomial σ K) (a : σ →₀ ℕ) : Prop where
  one : p.coeff a = 1
  vanish b : b ≠ a → w b ≤ w a → p.coeff b = 0

namespace Lead

variable {w : Weight σ} {p q : MvPolynomial σ K} {a b : σ →₀ ℕ}

lemma lower (h : Lead w p a) {b} (nz : p.coeff b ≠ 0) : w a ≤ w b :=
  le_of_not_gt fun lt => nz (h.vanish _ (ne_of_apply_ne w lt.ne) lt.le)

lemma coeff_match (h : Lead w p a) {b} (le : w b ≤ w a) :
    p.coeff b = (monomial a 1).coeff b := by
  rw [coeff_monomial]
  split
  · subst b; exact h.one
  · exact h.vanish _ (Ne.symm ‹_›) le

lemma mon (w : Weight σ) (a : σ →₀ ℕ) : Lead w (monomial a (1 : K)) a :=
  ⟨by simp [coeff_monomial], fun _ ne _ => by rw [coeff_monomial, ite_eq_right (Ne.symm ne)]⟩

lemma mul (hp : Lead w p a) (hq : Lead w q b) : Lead w (p * q) (a + b) := by
  have off (c) (le : w c ≤ w (a+b)) (d : (σ →₀ ℕ) × (σ →₀ ℕ))
      (mem : d ∈ antidiagonal c) (ne : d ≠ (a,b)) :
      p.coeff d.1 * q.coeff d.2 = 0 := by
    rw [← mem_antidiagonal.mp mem, map_add, map_add] at le
    by_contra nz
    have l := hp.lower (left_ne_zero_of_mul nz)
    have r := hq.lower (right_ne_zero_of_mul nz)
    exact ne (Prod.ext (by
      by_contra e; exact left_ne_zero_of_mul nz (hp.vanish _ e (by omega))) (by
      by_contra e; exact right_ne_zero_of_mul nz (hq.vanish _ e (by omega))))
  constructor
  · rw [coeff_mul, sum_eq_single_of_mem (a,b) (by simp) (off _ le_rfl)]
    simp [hp.one, hq.one]
  · intro c ne le
    rw [coeff_mul]
    exact sum_eq_zero fun d mem => off _ le d mem (by
      rintro rfl; exact ne (mem_antidiagonal.mp mem).symm)

lemma prod {ι : Type} (u : Finset ι) {p : ι → MvPolynomial σ K} {a : ι → σ →₀ ℕ}
    (h : ∀ i ∈ u, Lead w (p i) (a i)) :
    Lead w (∏ i ∈ u, p i) (∑ i ∈ u, a i) := by
  induction u using Finset.cons_induction with
  | empty => rw [prod_empty, sum_empty]; exact mon w _
  | cons i u _ ih =>
    rw [prod_cons, sum_cons]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

end Lead
end OAI.NumberTheory.EllipticRank.Apex
