module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendSpot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices

meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Spot frequencies and emission prices

Use fixed frequency exponents per color. The late actuator frequency
is shifted to account for three batches.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Tint

set_option autoImplicit false

open scoped Price

open Ep

variable [Epoch]

/-- Spot frequency exponent. -/
@[price_unfold] def x : Tint → ℝ
  | .P => p
  | .Q => q
  | .act => p - 3 * κ * DB

/-- Gap to modulation amplitude cap. -/
@[price_unfold] def rf : Tint → ℝ
  | .act => 1000000 * q
  | _ => r'

/-- Cost of emission. -/
@[price_unfold] def price (c : Tint) : ℝ := s * c.x

/-- Scheduling interval. -/
def ValidTime (c : Tint) (u : ℝ) : Prop :=
  match c with
  | .Q => -1 < u ∧ u < -0.5
  | _ => -0.4 < u ∧ u < -0.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Tint
