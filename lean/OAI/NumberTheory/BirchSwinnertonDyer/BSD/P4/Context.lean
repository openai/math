module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Sound


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.P2

structure Model (R : Realization) [R.World] extends ModelPlan where
  modelSolution : toModelPlan.Solution R

namespace Model

variable {R : Realization} [R.World]

class Full (M : Model R) : Prop where
  alphabet : M.alphabet = Set.univ
  exact : M.exact

variable (M : Model R) [M.Full]

theorem alphabet_univ : M.alphabet = Set.univ := Full.alphabet

theorem mem_alphabet (a : Letter) : a ∈ M.alphabet := by simp [M.alphabet_univ]

theorem full_exact : M.exact := Full.exact

end Model

structure Context where
  R : Realization
  [world : R.World]
  model : Model R
  [full : model.Full]

attribute [instance] Context.world Context.full

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
