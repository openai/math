module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket

/-!
# Coupon

For the relay. The data we can use in considering one or two
years of the construction. `pair` if two years; then we use
consecutive layers of year data (first `y`, then `z`). Otherwise,
`y = z`. The scale price `dw` is 1 or 0.

Results in the geometry can be stated in terms of a coupon and
the objects it determines. `Event` and `Ensemble` concern valid
calls in the first place.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo

variable [Request] [Design] [Forecast] [Zoom]

structure Coupon where
  y : Brochure
  z : Brochure
  pair : Bool
  dw : ℝ

def Coupon.day (c : Coupon) (b : Bool) : Brochure :=
  if b then c.z else c.y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
