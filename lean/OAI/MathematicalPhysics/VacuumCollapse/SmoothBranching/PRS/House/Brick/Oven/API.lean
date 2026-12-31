module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay

/-!
# Raw controlled solver

Makes the macro solver of `Brick.Spec` at a desk with a splitting
inverse for the gauge equation (on fields already supported on a side of
the seam) and the exact linearized Einstein solver on conserved sources.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven

set_option autoImplicit false

open Ultra

public class API : Prop where
  media (D : Desk) (B : Hy Box) :
    D.RawOK → D.Stock → D.RawSolver → Std 1 B → Ev (B.Playing D.p) →
      D.Bucket B → Media D.K D.p D.d D.base B

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven
