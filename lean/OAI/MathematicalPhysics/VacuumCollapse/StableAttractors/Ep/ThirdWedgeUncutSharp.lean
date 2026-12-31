module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPlanBook -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrimAPI

-- internal

/-!
# Sharp ruling placement
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- At the tuned knob `Sharp` holds on each active lens (key and waist-fan estimates
at shutter scale). Use `txTrim` to pay the leg stability hypothesis. -/
theorem sharp_seed : Usually (∀ l : ℋ Kit.Lens, Ev l.Ok → Sharp l (uSeedOn tuned l)) := /-impl-/ by
  refine (planBook.and txTrim).mono ?_
  intro _ h l hl
  have book := h.1 tuned (Ev.all tuned_norm) l hl
  exact book.sharp h.2.size (h.2.near (hl.mono fun h => h.1) (hl.mono fun h => h.2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
