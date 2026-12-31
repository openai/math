module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Theory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RealizationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.EnamelClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-! # Persistence closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith

theorem theory : Theory := by
  have := Carry.enamel
  have := LMS.centerAPI.{0}
  have := LMS.dichotomyAPI.{0}
  have := Digit.api
  have := EvalSimplex.proved
  have : Season := {}
  exact proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
