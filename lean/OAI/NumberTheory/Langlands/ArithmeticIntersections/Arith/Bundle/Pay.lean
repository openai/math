module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Rational approximants with an asymptotic degree bound

For shifting cuts it is useful to replace the degree at a cut by the
degree at a nearby approximant, paying vanishing error in both rank
distance and degree. In particular, “cheap” means asymptotically
nonnegative degree in this sense.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter

variable {R : Arith}

/-- Degree pays a varying charge, in the limit. -/
def Pays (A : R.Bundle) (X : ℝ → A.Cut) (d : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ Z, dist (X n) Z ≤ ε ∧ (↑(d n - ε) : EReal) ≤ A.d Z

/-- Cheap shifts (`transfer:core-cut` condition 1 in a neutral bundle). -/
abbrev Cheap (A : R.Bundle) (X : ℝ → A.Cut) : Prop := A.Pays X (fun _ => 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
