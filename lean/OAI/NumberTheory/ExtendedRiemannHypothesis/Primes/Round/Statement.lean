module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
Rounding statement for the prime excess (lines 920–1011). It converts excess relative to a
smooth **subprobability** on lifts into excess on a single fundamental domain for *all* scales
in the dilation band, even after trimming.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real

/-- Smoothed excess. Only count primes in a slightly smaller window than the one available for
the desired rounded fundamental domain. No support or exact normalization requirement on
`W`: missing probability can be assigned arbitrarily. -/
def Smoothed (b m q : ℕ) (H : Band) (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∃ W : ℝ → ℝ,
    (∀ x, 0 ≤ W x) ∧
    (∀ x y, W x ≤ W y + |x - y|) ∧
    (∀ x (s : Finset ℤ), ∑ k ∈ s, W (x + k * log q) ≤ 1) ∧
    ∀ s ∈ H.carrier,
      log q / d + 2 * ((b : ℝ) / m) ≤ ∑' p, w p *
        (if |log p.val - log (Xval b m) + log s| ≤ log b / 2 then
          W (log p.val - log (Xval b m) + log s)
        else 0)

def RoundStatement : Prop :=
  ∀ q J : ℕ, 1 < q → 100000 ≤ J →
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∀ (H : Band) (d : ℕ) (w : Nat.Primes → ℝ),
        H.carrier ⊆ Set.Icc (1 / (b : ℝ)) b →
        (∀ p, 0 ≤ w p) →
        (∀ p, w p ≤ log p.val / p.val) →
        Smoothed b m q H d w →
        ∃ L core, RegularL b m q L core ∧ BandExcess b m q H core d w

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
