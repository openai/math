module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Data

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.P2

namespace ModelPlan

public noncomputable def Solution :
    ModelPlan → (R : Realization) → [R.World] → Type 1 := by
  exact fun M R _ => ModelData R M

@[expose] public def Sound (M : ModelPlan) (R : Realization) [R.World] : Prop :=
  Nonempty (M.Solution R)

end ModelPlan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
