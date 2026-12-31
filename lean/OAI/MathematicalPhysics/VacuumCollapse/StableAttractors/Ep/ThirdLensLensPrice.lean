module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout

/-!
# The two lens prices
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Width exponent (in H units), common through a wire. -/
@[expose] def lensPrice [Epoch] [Cur] (p : Port) : ℝ :=
  if board.thick p then 0.80 else 0.98

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
