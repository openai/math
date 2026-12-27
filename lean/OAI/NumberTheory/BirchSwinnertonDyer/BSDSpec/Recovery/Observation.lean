module
public import Mathlib.Analysis.Complex.Basic


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

variable {L : Type} [MetricSpace L]

/-- Test with common bound `r` on sup and Lipschitz norms. -/
structure Test (S : Set L) (r : ℝ) (f : L → ℝ) : Prop where
  zero : ∀ x, x ∉ S → f x = 0
  bound : ∀ x, |f x| ≤ r
  lip : ∀ x y, |f x - f y| ≤ r * dist x y

/-- Fit allowing `k` wild locations and bounded-Lipschitz error `β`.
We need accuracy only testing away from those locations (test zero there). -/
def Fits (m : L → ℝ) (S : Set L) (k β : ℝ) (obs : List (L × ℝ)) : Prop :=
  ∃ K : Finset L, (K.card : ℝ) ≤ k ∧
    ∀ r : ℝ, 0 ≤ r → ∀ f, Test S r f → (∀ x ∈ K, f x = 0) →
      |(obs.map fun p => p.2 * f p.1).sum - ∑' x, m x * f x| ≤ β * r

def window (Y R : ℝ) : Set ℝ := {v | |v - Y| ≤ R}

/-- Box region extended to the right. In particular, on restricting tests to
`re ≤ 1/2`, there is no vanishing requirement along the right edge. -/
def box (Y R D : ℝ) : Set ℂ := {z | -D ≤ z.re ∧ |z.im - Y| ≤ R}

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
