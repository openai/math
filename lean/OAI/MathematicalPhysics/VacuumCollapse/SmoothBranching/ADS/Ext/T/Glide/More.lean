module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Guarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Half
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge

/-!
# Arc tests on the main annulus

* Torque, see `Half`. We take the arcs exactly equator-to-equator for
  the test (the pockets have centers *inside* such arcs).
* The slope test for arch clearance (ADS `rgeo`). On a right-hand
  graph of the main loop the latitude moves at speed ≈ len/3. There
  the **positive part** of radial velocity, moving away from the
  equator, is bounded by len times the small parameter h.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage

namespace Spine

variable [Zoom] (b : Spine K)

def radius (p u : K) : K := AxK.srad (b.chart (vec4 0 0 p u))
def lat (p u : K) : K := AxK.latitude (b.chart (vec4 0 0 p u))

/-- Arch clearance conditions. -/
structure Bow (h : K) : Prop where
  equator {p} : b.Near p → b.lat p 0 = 0
  slope {p u} : b.Near p → 0 ≤ u → u ≤ 0.2 →
    difZ (b.radius p) u 1 ≤ b.len * h
  up {p u} : b.Near p → |u| ≤ 0.2 →
    |difZ (b.lat p) u 1 / b.len - 1 / 3| ≤ 1 / 100
  away {p u} : b.Near p → 0.2 ≤ u → u ≤ 2 * K.pi - 0.2 →
    b.radius p u ≤ b.radius p 0 - 0.005 * b.len

  -- Transversality of the pitch family in this graph.
  right {p u} : b.Near p → |u| ≤ 0.2 →
    b.len / 2 ≤ difZ (b.radius · u) p 1
  lat_p {p u} : b.Near p → |u| ≤ 0.2 →
    |difZ (b.lat · u) p 1| ≤ b.len / 4
  radial_speed {p u} : b.Near p → |u| ≤ 0.2 →
    |difZ (b.radius p) u 1| ≤ b.len / 4

end Spine

variable [Request] [Design] [Forecast] [Block]

def BothLimited [Zoom] (x y : K) : Prop :=
  Limited (x / y) ∧ Limited (y / x)

/-- Further guarantees at dawn. -/
class Early.More [Early] : Prop where
  half : Half.Ready Early.annK.toSpine
  short : Half.Short.Ready Early.annK
  bow : Early.annK.toSpine.Bow hZ
  len : BothLimited Early.annK.len DZ
  offR : BothLimited Early.annK.offR (mon (0.95 * hVal))
  offL : BothLimited Early.annK.offL (mon (0.95 * hVal))
  a : Early.annK.a = mon (1.9 * hVal)
  near : Early.annK.near = hZ ^ 4
  quiet : Early.annK.quiet = mon (s 580)
  door : Early.annK.door = mon (s 578)

/-- Torque condition at any step. -/
class More [Script] : Prop where
  half [Zoom] [Desk] [Desk.Compact] [Scenario] : Half.Ready Scenario.ann.toSpine
  short [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Scenario.lane = .main → Half.Short.Ready Scenario.ann

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
