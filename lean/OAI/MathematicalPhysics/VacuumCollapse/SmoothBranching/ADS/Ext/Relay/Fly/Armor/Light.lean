module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Report
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Core

/-!
# Incidence repair on the gliders

See ADS breact, rgeo. For the gliding layer we may need incidence
repair. Here we give the requirements: the plan should follow
`Wind` and `route`, and we should have angular clearance subject to
the haze of this plan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo Silo.Passport Flare

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Head] [Loom] [Pen.Press] [PiecerAll]

section
variable [Zoom]

structure Call (y : Brochure) : Prop where
  settles : Settles y
  main : y.hall.lane = .main
  order : y.hall.mz = 1
  period {s t} : Round y.slip.time.inherited y.slip.time.slow s t →
    ∀ v x, y.nom (v + s) (AxK.shiftT t x) = y.nom v x
  wholesome (v x) : Wholesome 1e-7 (y.nom v x)

/-- Schedule with haze on only one layer. -/
structure Strategy (y z : Brochure) (plan : Year.Rank → Incidence.Plan) : Prop where
  zero {j} : j ≠ 4 → plan j = 0
  wind (j) : (troupe y z plan).Wind j
  route (j v) : ∀ Z ∈ Plate.band, Z ∈ (plan j).route v →
    0.99 * y.slip.dial.a ≤ y.hall.level Z.1 ∧
      Hall.radius Z.1 < 4 ∧ Gulf.Salvage y 31 (-7) v Z.1
  litmus {a : Take} : a.role = .fly → a.plays → a.b = y → a.crop = .full →
    Litmus a (plan 4).haze

end

variable [Aperture] [Vista] [Bell] [Rider]

class Light : Prop where
  get [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → s.i = 0 → Call s.b → ∀ z, ∃ plan, Strategy s.b z plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
