module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.VenueLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria

/-!
# Moving the relay rays

Interface coupling face and chamber poses to waves (`Rally`).
`Works` pays for motions including affine sliding through ray
ancestry; `Spark.Lease` gives extra control, including for
comparing waves. Such regularity credits concern waves living on
one or two consecutive years; the smoothed construction itself
will iterate for arbitrarily many years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc DSL Room Room.Zones

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Loom] [Facia] [Keel]
variable [PiecerAll]

namespace VenueLane

variable [Zoom] (j : VenueLane) (c : Coupon) (μ : K) (z : KV 4 → K)

/-- Running each of the chosen wings over this test.
A trace credit and a lift-with-phase credit. -/
structure Courses (a : Take) (t : Toll) : Prop where
  works (e) : Works 0
    (fun v => ⟨((a.stave v).wing e).chart, ((a.stave v).wing e).warp⟩)
    (j.probes c μ z)
  lease : j.cost c ≤ 1000 * t.charge → ∀ b ∈ j.probes c μ z, ∀ e,
    Spark.Lease false (a.gear t) a.short
      (fun u => a.half e (b u).1) (fun u => (b u).2)
      (fun l => Arc l ∧ Arc (fun u => (a.half e (b u).1).fringe.tile (l u).1))

end VenueLane

variable [Aperture] [Silo.Vista] [Bell] [Rider]

/-- Duties on these motion tests. -/
class Rally : Prop where
  runs [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p →
    ∀ (j : VenueLane) {z}, j.paid g.coupon Calendar.slow z →
      j.Runs g.coupon Calendar.slow z
  courses [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p →
    ∀ (j : VenueLane) {z}, j.paid g.coupon Calendar.slow z →
    ∀ d {t : Toll} {a : Take}, t.cap = 0 →
      a.At (g.day d) t → a.crop = j.crop → j.chooses a.role.rank →
        j.Courses g.coupon Calendar.slow z a t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
