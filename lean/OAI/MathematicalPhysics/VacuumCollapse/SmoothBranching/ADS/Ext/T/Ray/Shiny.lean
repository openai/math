module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Rule

/-!
# The birth certificate to use for the vortex
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

open Stage Stage.Scenario

section
variable [Zoom]

/-- Working level cutoff at birth. -/
def clearance (a : Hall K) : K := a.ann.a * a.ann.quiet / 10

end

variable [Request] [Design] [Forecast] [Block] [Rule] [Zoom]

/-- Certificate at birth. A version of the energy which comes with
an island protecting its dynamics, and agrees with the input graph
through the required region. -/
structure Shiny (d : Plate.Date) (a : Hall K) (y : Slip) (H T : Plate.Fn K) : Prop where
  regular : Plate.Regular (y.x * c 89) H
  time : Plate.Time 1 H
  spin : Plate.Spin a.mz H
  agrees : ∀ z ∈ Plate.slit, -clearance a ≤ a.level z.1 →
    (a.Cone (a.aperture + 3/y.X) z.1 z.2 ∨ a.level z.1 ≤ clearance a) →
    H z = T z
  badge : ∃ b : Plate.Badge, Plate.Birth Rule.rule d a y b ∧
    Plate.Marked b H ∧ clearance a ≤ b.frame.lo ∧
    ∀ z ∈ Plate.slit, (¬ Plate.Zone a y.X z.1 ∨ b.g.cover z ≠ 1) → Plate.AxialAt H z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
