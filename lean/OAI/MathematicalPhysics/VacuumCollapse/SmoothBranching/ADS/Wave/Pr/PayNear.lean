module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDraw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeInflate

/-!
# Proximity at the start of the dial family

Reflecting proof. The member of `Draw` at the rounded station is close
to the lit station, as witnessed here in the wave and layout parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

public section

open Screen

variable [Request] [Design] [Block] [Loom]
variable [OptNorm] [Tidy] [Draw] [Dress]
variable [Loft] [Vapor] [Lit]

class DrawNear : Prop where
  boat : ∃ v : Boat,
    v.reg = Draw.reg Dress.z₀ ∧
    v.actual = Dress.speed ∧
    v.Port (Loft.tray.trim (1+a₁)) false (1+a₁) ∧
    v.Near Lit.x.boat (life - c 140 * lumen)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
