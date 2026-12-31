module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-! Closure for `WireLiftAPI`. -/

@[expose] public section

open OAI.NumberTheory.Langlands ArithmeticIntersections.Arith

theorem OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.wireLiftAPI : Arith.WireLiftAPI := by
  exact @wireLiftAPI_of LiftAPI.proved HasWireExtensions.proved (fun L => Form.Interval.refl L)
