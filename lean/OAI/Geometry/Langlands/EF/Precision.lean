module

public import Mathlib.Algebra.Order.Field.Rat

/-!
# Dyadic and archimedean precision, definitions
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

/-- Entry lies on the grain-`p` grid. -/
def Grain (p : ℤ) (x : ℚ) : Prop := ∃ z : ℤ, x = 2 ^ p * (z : ℚ)

/-- Acceptable error at precision `p` (larger `p` is better). -/
def Noise (p : ℤ) (x : ℚ) : Prop :=
  ∃ g : ℚ, Grain p g ∧ |x - g| ≤ 2 ^ (-p)

/-- Height (denominator and archimedean control) with budget `p`. -/
def Tame (p : ℤ) (x : ℚ) : Prop :=
  Grain (-p) x ∧ |x| ≤ 2 ^ p

end OAI.Geometry.Langlands.EF
