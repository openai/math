module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenTaut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Server

/-!
# Upper starting-field bounds and periods

Basic estimates to use this field both in nomination and as the anchor
of wide and narrow radial renewal (ADS `rattach`); also time-shift
invariance including the year-zero spectator shift.

The local sharper bounds in upper regions and on the collar are
for relay geometry, in particular when it needs precise grazing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage Silo Harbor
open scoped Matrix.Norms.Elementwise

open Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block] [Script]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Vista]

structure Sun.Usable [Zoom] [Desk] [Desk.Compact] [Scenario] : Prop where
  width : UniformZ (scenario.dw * s 650) (Function.uncurry sun)
  budget : scenario.dw * (s 650 : ℝ) ≤ (slip 0).x
  symm (v x) : (sun v x).IsSymm
  time {u t} (ht : Round (slip 0).time.inherited (slip 0).time.slow u t) (v x) :
    sun (v + u) (AxK.shiftT t x) = sun v x
  drift : Drift venue sun (scenario.d ^ s 798)
  models : ModelsOn (sun 0) point.sun Set.univ
  tame : TameZ point.sun (Set.univ : Set (KV 4))
  early : (slip 0).age = 0 → ∀ v x,
    Price ((slip 0).f * (slip 0).page.v 234.2) (sun v x - venue x)
  shedHealthy {x} (hx : x ∈ scenario.bay) (hr : AxK.srad x ≤ 3.2) : Healthy (scenario.shed x)
  shift {u t} (ht : scenario.Time (advance u + t)) (v x) :
    sun (v + u) (AxK.shiftT t x) = sun v x
  sharp : Relay.SharpSun scenario.dw scenario.s scenario.slow sun
  collar : Relay.DawnTop scenario.dw scenario.d scenario.m scenario.s sun

class SunTheory : Prop where
  main [Zoom] [Desk] [Desk.Compact] [Scenario] (h : lane = .main) : Sun.Usable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
