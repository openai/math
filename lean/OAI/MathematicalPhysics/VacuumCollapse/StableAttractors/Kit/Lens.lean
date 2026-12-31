module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysCoarse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

/-!
# Reading a coarse bend from a kit lens
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Lens

set_option autoImplicit false

open Scan Ep Ray

/-- Coarse bend data of a lens. -/
def bend [Epoch] [Cur] (l : Lens) : Bend where
  pt := l.pt
  vel := clock (stationI l.pt) 0 l.z.2 • vel (stationI l.pt) 0 l.z.2
  fan := (fun θ => (Cast.fan l θ).z.2) '' Set.Icc 0 1
  remaining := l.remaining

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Lens
