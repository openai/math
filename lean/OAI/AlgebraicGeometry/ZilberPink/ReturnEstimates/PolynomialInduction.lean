module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.Algebra.MvPolynomial.Degrees
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support
import Mathlib.Data.Finsupp.Weight

/-!
# Internal polynomial induction

For standard arity and degree, we can use ordinary induction on
internal polynomials with coefficient conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.Groups MvPolynomial

/-- Internal polynomial. -/
abbrev MP [M : World] (i : ★ FI) := ★(MvPolynomial i ℂ)

abbrev Exponents [M : World] (i : ★ FI) := ★(i →₀ ℕ)

section
variable [M : World] {i : ★ FI}

def Coeffs (Q : ★ ℂ → Prop) (p : MP i) : Prop :=
  ∀ d : Exponents i, Q ☆(coeff d p)

theorem Coeffs.mono {Q R : ★ ℂ → Prop} {p : MP i}
    (hp : Coeffs Q p) (h : ∀ x, Q x → R x) : Coeffs R p :=
  fun d ↦ h _ (hp d)

abbrev LimitedDegree (p : MP i) : Prop := Standard ☆(totalDegree p)

/-! Thin wrappers for a uniform presentation. -/
namespace MP
abbrev zero (i : ★ FI) : MP i := ☆0
abbrev C (i : ★ FI) (x : ★ ℂ) : MP i := ☆(MvPolynomial.C x)
abbrev X (j : ★ i.α) : MP i := ☆(MvPolynomial.X j)
abbrev add (p q : MP i) : MP i := ☆(p + q)
abbrev mul (p q : MP i) : MP i := ☆(p * q)
abbrev neg (p : MP i) : MP i := ☆(-p)
abbrev eval (p : MP i) (x : ★(i → ℂ)) : ★ ℂ := ☆(MvPolynomial.eval x p)
abbrev coeff (p : MP i) (d : Exponents i) : ★ ℂ := ☆(MvPolynomial.coeff d p)
end MP
end

private abbrev mon [M : World] {i : ★ FI} (d : Exponents i) (x : ★ ℂ) : MP i :=
  ☆(monomial d x)

private theorem mon_induction :
    ∀ᵂ M, ∀ {i : ★ FI} (x : ★ ℂ) (P : MP i → Prop),
      P (MP.C i x) → (∀ p j, P p → P (p.mul (MP.X j))) →
      ∀ (n : ℕ) (d : Exponents i), ☆(d.degree) ≤ n → P (mon d x) := by
  eventually M =>
  intro i x P hC hX n
  induction n with
  | zero =>
    intro d hd
    have : mon d x = MP.C i x := by
      transfer [hd]
      simp [Finsupp.degree_eq_zero_iff] at hd
      subst d
      rfl
    exact this.symm ▸ hC
  | succ n ih =>
    intro d hd
    rw [Nat.cast_succ] at hd
    by_cases hd' : ☆(d.degree) ≤ n
    · exact ih d hd'
    obtain ⟨e, j, he, h⟩ :
        ∃ (e : Exponents i) (j : ★ i.α), ☆(e.degree) ≤ n ∧
          mon d x = (mon e x).mul (MP.X j) := by
      transfer [hd, hd']
      have hd0 : 1 ≤ d.degree := by omega
      obtain ⟨g, hgd, hg⟩ := d.exists_le_degree_eq 1 hd0
      obtain ⟨e, rfl⟩ := le_iff_exists_add'.mp hgd
      obtain ⟨j, rfl⟩ : g ∈ Set.range (fun j ↦ Finsupp.single j 1) := Finsupp.range_single_one ▸ hg
      rw [map_add, hg] at hd
      exact ⟨e, j, by omega, by rw [monomial_add_single, pow_one]⟩
    rw [h]
    exact hX _ _ (ih _ he)

private abbrev partialSum [M : World] {i : ★ FI} (p : MP i) (s : ★(Finset (i →₀ ℕ))) :
    MP i := ☆(∑ d ∈ s, monomial d (coeff d p))

theorem mv_induction :
    ∀ᵂ M, ∀ {i : ★ FI}, Standard ☆(Fintype.card i) →
      ∀ (Q : ★ ℂ → Prop) (P : MP i → Prop),
        P (MP.zero i) →
        (∀ x, Q x → P (MP.C i x)) →
        (∀ p j, P p → P (p.mul (MP.X j))) →
        (∀ p q, P p → P q → P (p.add q)) →
        ∀ p, LimitedDegree p → Coeffs Q p → P p := by
  eventually M =>
  intro i hi Q P h0 hC hX hadd p hp hq
  obtain ⟨D, hD⟩ := hp
  have hall (n : ℕ) (s : ★(Finset (i →₀ ℕ)))
      (hs : ☆(s ⊆ p.support)) (hc : ☆(s.card) ≤ n) :
      P (partialSum p s) := by
    induction n generalizing s with
    | zero =>
      have : partialSum p s = MP.zero i := by
        transfer [hc]
        simp at hc
        simp [hc]
      exact this.symm ▸ h0
    | succ n ih =>
      rw [Nat.cast_succ] at hc
      by_cases hsc : ☆(s.card) ≤ n
      · exact ih _ hs hsc
      obtain ⟨d, t, hd, ht, htc, he⟩ :
          ∃ (d : Exponents i) (t : ★(Finset (i →₀ ℕ))),
            ☆(d.degree) ≤ D ∧ ☆(t ⊆ p.support) ∧ ☆(t.card) ≤ n ∧
            partialSum p s = (mon d (p.coeff d)).add (partialSum p t) := by
        transfer [hD, hs, hc, hsc]
        classical
        obtain ⟨d, hd⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨d, _, ?_, (Finset.erase_subset d s).trans hs, ?_, ?_⟩
        · rw [hD]
          exact le_totalDegree (hs hd)
        · rw [Finset.card_erase_of_mem hd]
          omega
        · exact (Finset.add_sum_erase s _ hd).symm
      rw [he]
      exact hadd _ _ (‡mon_induction _ P (hC _ (hq d)) hX D d hd) (ih t ht htc)
  obtain ⟨m, hm⟩ := hi
  have hmem : P (partialSum p ☆(p.support)) := by
    apply hall ((D+1)^m)
    · transfer; exact fun _ h ↦ h
    · rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      transfer [hD, hm]
      rw [Nat.cast_id] at hm
      rw [hD, hm]
      exact p.card_support_le
  have : partialSum p ☆(p.support) = p := by transfer; exact (as_sum p).symm
  exact this ▸ hmem

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
