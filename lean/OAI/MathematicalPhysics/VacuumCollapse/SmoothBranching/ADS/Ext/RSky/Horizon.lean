module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Vane.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitTrack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Peak

/-!
# Duties at the apertures

In the high optical normalization of ADS (`roptic`):

* freshness through a neighborhood of the photon sphere over the
  top range of inclinations (including a variable strip just below
  the limiting one);
* a way of moving the schedule on that strip (arcs go through
  apertures);
* a criterion for safely making deposits below, including in the
  overlap.

These use the incident geometry: a launch at the equator, and
the legacy lens. Use `sky` to read from a point on the lens the
base coordinates appropriate for launches.

Here we only require launch behavior, not the claims about the
optical graph in `Vane.Clear`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Harbor G Ultra Ext.Stage G.Stage Desk Set

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Legacy]

namespace Wave
variable [Zoom] (a : Wave)

def sky (v : K) (u : TS K) : KV 4 :=
  vec4 (u.1 - a.shift v) (a.p.lens.x u 0) (a.p.R u) (a.p.lens.x u 2)

structure Vista (b : Vane) (m : a.Move) : Prop extends m.Correct where
  fresh (v : K) (u : TS K) :
    u ∈ a.p.tube → u.c ∈ Icc 0.239 1.1 →
    High (a.w 1) (u.2.1 1 - 3,u.2.2 1) →
    (u.I = 1 ∨ 0.2401 ≤ u.c) →
    a.D u.c ≤ 53.2 * a.δ →
    b.Needed 53.6 v (a.sky v u) ∧
    (a.D u.c ≤ 0.005 * a.δ → b.Needed 0.01 v (a.sky v u)) ∧
    (a.D u.c ≤ -(0.0001 * a.δ) → b.Needed 0 v (a.sky v u))

  arc (x : K → Label K) (z : K → Cylinder K) :
    m.schedule.Trial x → Arc z →
    (∀ t ∈ ZoomCalc.delta, z t ∈ disc (a.w 1) (x t,0)) →
    let u t := a.train (z t)
    let v t := (z t).1.v
    let q t := a.sky (v t) (u t)
    let k t := a.p.lens.mom (u t)
    Arc (fun t => a.p.lens.base (u t)) ∧
    (∀ t ∈ ZoomCalc.delta, b.Moves b.angularFee b.fee (v 0) (v t) (q 0) (q t) ∧ High b.fee (k t - k 0)) ∧
    ((∀ t ∈ ZoomCalc.delta, b.Needed 0 (v t) (q t)) ∨
      ((fun t => (v t, q t)) ∈ b.probes ∧ ∀ t ∈ ZoomCalc.delta, Vane.Halo (k t)))

  clear (v : K) (u : TS K) (z : KV 4) :
    u ∈ a.p.tube → u.I = 1 → u.foot = u →
    0.093 ≤ u.c → 51.99 * a.δ ≤ a.D u.c →
    Cart.size (z - a.sky v u) ≤ a.D u.c * a.d 610 →
    |a.p.lens.x u 2| ≤ (a.y.X ^ 2)⁻¹ → 0 < u.2.2 2 →
    (|a.D u.c| ≤ 3 * a.d 273 → 20 ≤ a.y.age.val →
      2 - K.cos (a.p.slow*u.1 - a.p.patch.1) - K.cos (a.p.lens.x u 0 - a.p.patch.2) ≤ a.d 353) →
    b.Awash v z

end Wave

variable [Morn] [Shed] [Lamp] [Script]

class Horizon : Prop where
  main [Zoom] [Desk] [Compact] [Scenario] (a : Wave) (b : Vane) :
    Scenario.lane = .main → a.p = scenario →
    Reads a.peak (a.p.atWorld Crystal.peak) →
    a.Valid → b.Launches a.p a.y a.z →
    ∃ m, a.Vista b m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
