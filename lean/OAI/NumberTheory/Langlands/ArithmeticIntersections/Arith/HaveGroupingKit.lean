module

public import OAI.NumberTheory.Langlands.BaseAmbient

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast.Sampling
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast.Specializing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Place.Cast

public theorem haveGroupingKit : HaveGroupingKit := by
  have := EvalSimplex.proved
  exact ⟨fun R => @GroupingKit.mk R (grouping R) (groupingEval R) (groupingSpec R)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
