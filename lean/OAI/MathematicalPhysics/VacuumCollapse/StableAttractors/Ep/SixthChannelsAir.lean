module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsTuned

-- internal

/-!
# Interior auxiliary fields for the feedback problem

Equality between the installed auxiliary fields and the effective
(frozen) auxiliary fields of the tuned law on the nominal metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public theorem aux_frozen :
    Usually (Ev (Set.EqOn Region.interior.aux frozenStar.a (Cyl.tube 1))) := /-impl-/ by
  apply Usually.mono (Fill.climate.and tunedFIR)
  rintro _ ⟨c, t⟩
  evt [c.aux_i, t.now] with h s
  rwa [s.frozen]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
