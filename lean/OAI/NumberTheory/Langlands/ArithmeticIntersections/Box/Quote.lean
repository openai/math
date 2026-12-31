module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Cheap

/-!
# Explicit field price
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

variable {L : ℝ}

/-- Cell quote `toric:fieldcost` using the constants of `mixed:singleton`.
Includes the rank multiplier. -/
def Box.quote (B : Box L) (F : GField) (s : Set F.G) (r w : ℝ) : ℝ :=
  r * (haarProb F.G).real s * B.moment * (w + B.age * Price.rate F B.band.len)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
