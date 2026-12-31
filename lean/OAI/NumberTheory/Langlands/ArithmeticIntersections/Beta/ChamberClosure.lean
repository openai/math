module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Recipe.RecipeClosure

/-! # Chamber theorem -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

public theorem chambers : Chambers :=
  fun _ _ a _ hε ↦ (Recipe.law a).some hε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
