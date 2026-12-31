module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier

/-!
# Activation checks: relay contribution

See ADS breact, incidence and peeling. The geometry must clear
certain angular tests (for peeling) and, where these may fail,
facilitate repair by transport along characteristics. This is
the part past the short-chord layers, for an actual year.

For gliding packets, angular clearance may fail near rays going
the length of a glide arc, and the plan's waste is at the end
of such arcs, already well covered by lower ranks. We take the
elementary implication `Settles` as input so we can make use of
the short-chord contributions to that coverage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo Silo.Passport

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Head] [Loom] [Pen.Press]

section
variable [Zoom]

def Settles (y : Brochure) : Prop :=
  ∀ v x, Gulf.Salvage y 3 10 v x → 1 ≤ y.through 3 v x

/-- The angular checks, incidence plans, and control of their routes. -/
structure Clouds (y z : Brochure) (plan : Year.Rank → Incidence.Plan) : Prop where
  zero (j) : j.val < 3 → plan j = 0
  wind (j) : (troupe y z plan).Wind j
  route (j v) : ∀ Z ∈ Plate.band, Z ∈ (plan j).route v →
    0.99 * y.slip.dial.a ≤ y.hall.level Z.1 ∧
      Hall.radius Z.1 < 4 ∧ Gulf.Salvage y 31 (-7) v Z.1
  focused {c} : c ∈ (troupe y z plan).active → 3 ≤ c.rank.val →
    ((troupe y z plan).now c).Focused y.nom
  clear {c} : c ∈ (troupe y z plan).active → 3 ≤ c.rank.val →
    ∀ {v Z}, Act.Query (troupe y z plan).toGeography c.rank v Z →
    ((troupe y z plan).now c).ClearAt v (Plate.shell ((troupe y z plan).energy v) Z)

end

open Stage

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext]

class Report : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → Settles current → ∃ plan, Clouds current ahead plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare
