module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Junction chamber data

Stage inputs common to operating on the slab: two consecutive
sets of price exponents; chamber dimensions; `full` and `silent` WKB
systems (for through-errors and for the lower stage, respectively);
fields being passed along; metrics for the beacon.

ADS `jbelt` (junction with load), `dstations` (actual use at a stage).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

structure Chamber extends Room where
  /-- Current stage (in particular giving the junction menu). -/
  y : Year
  /-- Next stage (prices for the WKB system). -/
  z : Year
  /-- Chambers for `z`. -/
  dial : D.Dial K
  full : D.Studio
  silent : D.Studio
  lead : D.Wind full
  ledger : D.Ledger
  /-- Beacon (in unscaled moving frame). -/
  b : Metric
  /-- Quiet extension (same). -/
  shh : Metric

namespace Chamber

variable (c : Chamber)

structure Currency (p : Params) : Prop where
  menu : c.y.menu = p.m
  now : c.y.f = p.weight
  future : c.z.x = p.weight
  advance : p.m.Next c.z.menu

abbrev p := c.z.p 0
abbrev top := c.z.P 31

/-- Price parameter for the beacon. -/
abbrev eta : ℝ := c.z.f * c.z.menu.v 234

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
