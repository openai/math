module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalSolution

/-!
# Family of solutions (at fixed background)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
open SmoothBranching

/-- Data in both theorems for fixed background `s`. Each choice of the three
disk coordinates `y` gives a whole segment of experiments (`b` varying). -/
structure Experiment where
  sol : ℝ × V 3 → Solution
  B : V 3 → ℝ
  C : V 3 → ℝ

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
