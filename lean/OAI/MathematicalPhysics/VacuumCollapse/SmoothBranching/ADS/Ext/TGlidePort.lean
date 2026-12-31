module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Ports for the annulus and placements

* Read `Bus.ann` and `Bus.spot` from the **environment**.
* For the main startup there is also `Bus.ann0`. At an early step
  this will (eventually) match exactly the raw data used *before*
  making the schedule; in particular we can use this for building
  other raw data for step zero.

See also `T.Glide.Early`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open T.Glide Ultra ZoomCalc Stage

noncomputable section

abbrev Bus.ann (b : Bus) : Ann ℝ := b.get 2960000
abbrev Bus.ann0 (b : Bus) : Ann ℝ := b.get 2960001
abbrev Bus.spot (b : Bus) : ℤ → Spot ℝ := b.get 2960002

/-- For the main lane, data anticipating the schedule: annulus
with a temporary choice of depth origin; placements indexed
by non-negative (standard) integers. -/
class T.Glide.Early [Request] [Design] [Forecast] [Block] where
  ann : Hy (Ann ℝ)
  spot : Hy (ℤ → Spot ℝ)

namespace Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Annulus read into K. -/
abbrev ann : Ann K := Ann.shadow point.env.ann

/-- Placement read into K. Index relative to current step. -/
abbrev spot (i : ℤ) : Spot K := Spot.shadow (point.env.spot (Desk.here.i + i))

end Stage.Scenario
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
