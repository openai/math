module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Post
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Cue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI

-- internal

/-!
# Long-flight estimates

This completes the proof of `PostKit`:
`Cue` assembles the results under an echo shift property, which follows
from the probe geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false

public theorem postKit : Usually PostKit := /-impl-/ by
  refine (Flight.fitted.and probeGeometry).mono ?_
  rintro _ ⟨fit, photo⟩
  apply Flight.kit
  evt [Photo.data] with h
  exact h.from_shift false

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line
