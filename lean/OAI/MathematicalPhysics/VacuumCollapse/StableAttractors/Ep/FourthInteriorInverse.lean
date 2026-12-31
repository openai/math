module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorCore
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorRough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLowInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorNominalEnd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorGentleSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# The two-sided nominal inverse

Assemble `Ready` at each admissible rate and invoke the inversion
machinery. This is our EInvert nominal result; see Interior.Core. Further response estimates building
on this are in Interior.Special.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

/-- Main inversion theorem on the working cylinder. -/
theorem inverse : Usually (EngineInverse respond) := /-impl-/
  open Fourth.I in by
    generic e =>
      have : Ground := ⟨demand% Ep.wedges⟩
      have := demand% ladder
      have n := demand% nominal_end
      have ha := n.anchor (demand% roughRed)
      obtain ⟨_, _, ink⟩ := demand% ink_good
      unfold respond
      refine Classical.epsilon_spec (p := EngineInverse)
        (nominal_inverse ?_ ha n.shift (ink.mono fun h => h.window false))
      obtain ⟨_, h⟩ := demand% ingredients
      intro γ w
      have p := h .nominal n.rack γ ⟨w, by rintro ⟨⟩⟩
      exact ⟨w, p.toForward, nominal_step p.toForward p.single (n.refund γ w)
        ((demand% gentle_solver) γ w p.toForward p.small)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
