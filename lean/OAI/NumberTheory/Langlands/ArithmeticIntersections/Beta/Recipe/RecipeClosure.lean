module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Recipe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberBuild
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-! # MS chamber recipe -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

public theorem Recipe.law {p : ℕ} [Fact p.Prime] (a : Params p) : Recipe.Law a :=
  recipe_of_closed a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
