module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutTour -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutFestival

-- internal

/-!
# Output: global geometry and macro estimates (EUncut)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Geometry, gate prediction, vacuum and stability of the chosen uncut fields,
for every admissible knob. See `Host` for the specification. -/
theorem uncutBook : Usually (∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) → UncutBook k) := /-impl-/ by
  refine Studio.show_time.mono ?_
  rintro _ ⟨l, c, s⟩ k b
  exact (s k b).complete

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
