module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Recovery

/-!
# Prescribing rank adjustments

Allow any specified neutral tensor twists of appropriate rank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith

variable {R : Arith} {A : Row R.B}

/-- We can calibrate even if ranks only approximate the desired one from
above (for example by rounding up to an integer). -/
def Tailor (t : ℝ → R.Bundle) : Prop :=
  ∀ ⦃x⦄, 0 < x → (t x).Neutral ∧ x ≤ (t x).rank ∧ (t x).rank ≤ x + 1

def Tagged (c : Crop A) (t : ℝ → R.Bundle) (b : ℝ) : Prop :=
  c.tensor.bdl = t (b / c.row.bdl.rank)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
