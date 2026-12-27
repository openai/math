module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Data
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Sound

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

public theorem ModelPlan.solution_eq (M : ModelPlan) (R : Realization) [R.World] :
    M.Solution R = ModelData R M := by
  rfl

/-- Expansion of the soundness criterion. -/
public theorem ModelPlan.sound_iff (M : ModelPlan) (R : Realization) [R.World] :
    M.Sound R ↔ Nonempty (ModelData R M) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
