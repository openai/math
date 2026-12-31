module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark

/-!
# Source-slot conventions [V] F1–3
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

/-- Rate and order assumptions for the subtraction construction.
Independent of the metric and the period. -/
structure Good (c : Config) (v : Rates) : Prop extends Rates.Good v c.α where
  many : 10 ^ 6 ≤ c.N
  deep : 10 ^ 12 * c.N ≤ c.D
  reg : 1000 * (c.W : ℝ) < v.s

/-- Homogeneity exponent for the leading radiation. -/
def m (v : Rates) : ℝ := v.s - 1 / 2 - (v.α 0 + v.α 1) / 2

/-- A spatial point with given relative coordinates about the focus. -/
def here (v : ℝ) (θ : X 2) : X 3 := focus + X.cons v θ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
