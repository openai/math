module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Enamel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI.SampleClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

/-! # Prerequisites for Carry -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
open Arith

theorem enamel : Enamel := by
  have := GoodModelAPI.proved
  have := SampleAPI.proved
  have := LimitSpecAPI.proved
  have := EvalRank.proved
  have := HaveTiltTrick.proved
  have := haveGroupingKit
  have := haveMinimize
  have := LMS.jTheory.{0}
  exact {}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
