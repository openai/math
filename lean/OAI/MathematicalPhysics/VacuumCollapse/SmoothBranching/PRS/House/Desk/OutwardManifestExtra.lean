module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerClean

/-!
# Backing geometry

Properties of the level-one anchor of a prepared station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk

set_option autoImplicit false

@[expose] public section

open Ultra Cyl

structure Extra (D : Desk) : Prop where
  clean (m : ℕ) : Ev (Clean m D.p D.raw)
  base (b) : Ev (Base (face b D.raw))
  ward : Ev (Vacuum.Hardened D.raw)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Desk
