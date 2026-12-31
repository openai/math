module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk.BrickBoxed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerBay

/-!
# Certificate for a station

Raw data, outward chamber preparation and auxiliary actuator readiness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk

set_option autoImplicit false

@[expose] public section

open Ultra

structure Cert (D : Desk) (B : Hy Box) : Prop extends RawOK D, Boxed D B where
  stock : D.Stock

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk
