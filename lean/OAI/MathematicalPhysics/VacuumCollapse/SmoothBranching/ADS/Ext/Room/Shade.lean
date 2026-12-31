module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Upper/lower selectors at renewal

Selectors carried into the next nomination on the main lane, to
secure exact agreements even after reconstruction at rezoom.

These are period-compatible, smooth in the field coordinates, and
independent of any spectator. Made early in the step so that they can
already be used to compute the next nomination. See ADS `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage

structure Shade.Fit [Zoom] (w : ℝ) (f : K) (a : KV 4 → K) : Prop where
  bounds (x) : a x ∈ Set.Icc 0 1
  width : UniformZ w a
  time {t} (ht : IntK (f * t / (2 * K.pi))) (x) : a (AxK.shiftT t x) = a x

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

class Shade where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : KV 4 → K
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : KV 4 → K

open Calendar (slip)
attribute [local instance] Scenario.calendar

class Stamp [Bell] [AlmanacTables] [Shade] : Prop where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Shade.Fit ((slip 0).x * c 92) (slip 0).time.inherited Shade.upper
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Shade.Fit ((slip 0).x * c 92) (slip 0).time.inherited Shade.lower

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
