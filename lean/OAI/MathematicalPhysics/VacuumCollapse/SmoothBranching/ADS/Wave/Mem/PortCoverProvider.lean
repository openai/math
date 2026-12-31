module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortAnchor

/-!
# Geometry of the chart

Reflecting proof. This completes the static geometry and analytic
cover needed for the cell solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

public section

section
open ZoomCalc Pack

variable [Request] [Design] [Block] [Loom]
variable [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory] [Kinematics]
variable [ArcTheory] [ElemTheory] [RibbonTheory] [LinChangeTheory]
variable [KIPTheory] [IntegrationTheory] [GenericTheory] [FitTheory]
variable [Through] [CellarTheory] [BarTheory]
variable [KGeom] [MomentTheory] [TubeTheory]
variable [TransferTheory] [FilterTheory]
variable [ChaseTheory] [AFTheory]

theorem coverProvider : CoverTheory where
  room := Venue.port_room
  joint_limit := Vars.Joint.port_limit
  same := Seat.port_carry
  frame h k := (h.ledger k).frame
  slopes := Seat.Stop.slopes
  near h := h.port_near
  turns := Seat.Stop.turns
  rest := Seat.Stop.rest
  arc h s z l b d :=
    let g := Seat.Course.mk (fun _ ht => (h _ ht).1.ledger (h _ ht).2) s z l b d
    ⟨g.form, g.innards.1, g.eqn⟩
  joint := Seat.port_joint
  jac_joint := Seat.port_jac_joint

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.coverProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
