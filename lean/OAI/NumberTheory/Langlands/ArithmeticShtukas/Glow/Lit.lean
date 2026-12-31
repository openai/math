module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Visibility

/-!
# Visibility estimate along a single path

This version gives the estimate directly on a
scalar reading of the **input**, not an iterate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

variable {C : TriCat.{0}}

/-- Quantitative visibility with one path, in geometric heights `u ≥ 1`.
We work with a margin `s`, usually `0.435 ≤ s ≤ 7 / 16`. The degree `g` is
a grid timing budget used to schedule paths of length `j`. The constant
`K` can be arbitrarily poor (constant at a single context, not across all
contexts). The step-weight w is a positive normalization (1
if the target of the arrow has already been normalized). -/
def Lit (P : ℝ → Price C) (g : ℕ) (a : Bow C) (w : ℝ) (f : C → ℂ) (s K : ℝ) : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ u : ℝ, 1 ≤ u → K * j^g ≤ u → ∀ ⦃p X⦄,
    (P u).Icc (p+s) (p+1-s) X →
      ‖f X‖ ≤ K * w ^ j * (P u).rk p ((a^j).β.app X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
