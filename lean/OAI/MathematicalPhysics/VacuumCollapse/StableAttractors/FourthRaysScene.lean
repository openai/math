module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysCoarse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Lens

-- internal

/-!
# Coarse scenes

Installed scenes for coarse ray paths. Depend on the Kit nominal
layout, not on the tuned metric construction.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Scan Cyl

/-- Bend records for all lenses, in the inner cylinder, including period copies. -/
def Ep.bends [Epoch] [Cur] : Set Bend := /-impl-/
  {b | ∃ l : Kit.Lens, l.Ok ∧ l.bend = b}

/-- Fixed coarse scene in each propagation region. -/
@[expose] def Region.scene [Epoch] [Cur] : Region → Scene
  | .interior => ⟨Ep.station.wide .inner, Ep.work 100, Ep.bends⟩
  | .annulus =>
    ⟨Ep.station.wide .inner, {x ∈ tube 1 | 0.5 * Ep.rimDelta ≤ Ep.radial x}, ∅⟩
  | .exterior => ⟨Ep.station.wide .outer, tube 1, ∅⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
