module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Dot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchPolarizations

-- internal

/-!
# Gauge lift at the ribbon seed

Interface to `Polarizations`: just the smoothness for the design step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch

set_option autoImplicit false

public theorem smooth_lift : Usually (∀ d : Dot, d.Solid → CAt ⊤ Dot.lift d) := /-impl-/
  Filter.Eventually.of_forall fun _ _ h => h.smooth_lift

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch
