module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.PathStep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunSpec

/-!
# ERun step-reach relation

Specializes `Trace`, `Spec` using any step of `Path.Step` with tolerance
`fuzz` and broad-update bound `grazing` at the given clock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Step relation used by ERun. -/
def stepReach [Epoch] [Cur] (c : Clock) (R : Region) : Reach :=
  fun b => StepReach R.scene R.rulings (grazing c.S) fuzz b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
