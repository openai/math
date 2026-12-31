module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemote
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorCorridor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Comparison of exterior marker with the station certificate
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open Cyl

/-- Accuracy even through first derivatives. -/
public theorem postX_cert : Usually (
    (View.of H (tube 1)).Low 1 (-9 * υX)
      (fun x => postX .outer x - (0.25 - cert .outer x))) := /-impl-/ by
  generic e =>
    exact (demand% EX.reference).error

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
