module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian finite-height explicit formula (specification)

The form needed for the prime excess lemma (Chapter 2). Compared with
the global explicit formula of the paper, we:

* use a rectangle of fixed, sufficiently large height instead of
  crossing all the zeros; variance grows like log of prime scale so
  even losses on horizontal segments are exponentially small;
* work with a Dirichlet series already omitting higher prime powers;
  we need meromorphicity only to the right of 1/2;
* only state a lower bound, with loose constants, after truncating on
  the prime side.

No zero-counting estimate, growth condition at infinity, or even
separation estimate for poles is needed: all poles crossed are from
one finite set.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter
open scoped Topology ComplexConjugate

/--
Finite explicit formula used to detect an off-line pole.

`w` is a family of real prime weights (including the analogue of
`log p / p`), `r` a family of residue functions on the half-plane
strictly right of 1/2.

Given one pole `ρ` of one of these series, bounded away from the
critical line, we pick a common finite set of poles `S` (strictly
inside the strip) including `ρ`, stable by conjugation. Repeated
poles across the family are allowed.

`T` is the logarithmic prime scale, `u` the log dilation, `c*T`
the variance, `b` the period on log scale. `W` is the smoothed
log-interval weight from the paper; only nonnegativity, a Lipschitz
bound and an upper bound for its periodization are used downstream.
`A` can be taken as the transform of the unsmoothed interval.
-/
def Explicit {G : Type} (w : G → Nat.Primes → ℝ) (r : G → ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 1000 →
    ∀ ρ : ℂ, 1 / 2 + 10 * δ < ρ.re → ρ.re < 1 → (∃ g, r g ρ ≠ 0) →
    ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ),
    ∃ S : Finset ℂ, ρ ∈ S ∧
      (∀ z ∈ S, conj z ∈ S) ∧
      (∀ z ∈ S, 1 / 2 < z.re ∧ z.re < 1) ∧
      (∀ z ∈ S, ∃ g, r g z ≠ 0) ∧
      ∀ b : ℝ, 0 < b →
      ∃ A : ℂ → ℂ, (∀ z ∈ S, A z ≠ 0) ∧
        (∀ z ∈ S, A (conj z) = conj (A z)) ∧
        (∀ z ∈ S, z.im = 0 → 0 < (A z).re) ∧
        ∀ᶠ T : ℝ in atTop, ∃ W : ℝ → ℝ,
          (∀ x, 0 ≤ W x) ∧
          (∀ x y, W x ≤ W y + |x - y|) ∧
          (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * b) ≤ 1) ∧
          ∀ g : G, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
            b * (r g 1).re +
                ∑ z ∈ S, (r g z * A z * Complex.exp
                  ((z - 1) * ((T : ℂ) - u) + (c : ℂ) * T / 2 * (z - 1) ^ 2)).re
              - Real.exp ((-1 / 2 + 5 * δ) * T) ≤
            ∑' p : Nat.Primes, w g p * (if |Real.log p.val - T + u| ≤ R then
              W (Real.log p.val - T + u) else 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
