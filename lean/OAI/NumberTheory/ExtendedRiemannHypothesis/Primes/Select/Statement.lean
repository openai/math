module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Statement

/-!
# Weighted excess: selection statement
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped ComplexConjugate

/-- The weighted excess lemma (a:weighted in the manuscript), with parameters specialized for
rounding on regular bands, for any family with the finite Gaussian explicit formula.

* `w g` is the prime weight including the log factor.
* `r g` is the family of residues.
* The hypotheses include that at a real pole strictly between 1/2 and 1 the residues
  sum to zero (as in a:realclass), and that there is some off-line pole (real or complex)
  in this family.
* As in the paper the conclusions concern a Lipschitz weight (we only need a
  *sub*probability, using a cutoff in the sum). We require the excess on a whole band
  of dilations at each sufficiently large scale, with one choice of `g` working for all
  these scales.
-/
@[expose] public def Selects : Prop :=
  ∀ {G : Type} [Fintype G] {w : G → Nat.Primes → ℝ} {r : G → ℂ → ℂ} {d : ℕ},
    Gaussian.Explicit w r →
    (∀ g, r g 1 = 1 / (d : ℂ)) →
    (∀ g (z : ℂ), 1 / 2 < z.re → r g (conj z) = conj (r g z)) →
    (∀ x : ℝ, 1 / 2 < x → x < 1 → ∑ g, r g x = 0) →
    (∃ (g : G) (z : ℂ), 1 / 2 < z.re ∧ z.re < 1 ∧ r g z ≠ 0) →
    ∀ᶠ J : ℕ in atTop, ∀ q : ℕ, 1 < q →
      ∃ g c, 0 < c ∧ ∀ᶠ b : ℕ in atTop,
        let m := b ^ J
        ∃ H, RegularH b m c H ∧ Smoothed b m q H d (w g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
