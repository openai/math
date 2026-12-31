module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Prefix domains
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Test through (and including) time b. -/
def through {K : Scale} (d : View K (X 4)) (b : ℋ ℝ) : View K (X 4) :=
  d.restrict (fun x => Ev (x 0 ≤ b))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
