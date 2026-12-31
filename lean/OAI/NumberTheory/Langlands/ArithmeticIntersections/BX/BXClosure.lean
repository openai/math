module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Plus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.EnamelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.SelectionBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.RealizationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TheaterClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.CarryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureBX
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI.QevalClose
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportClosure

/-! # BX closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

theorem theoryPlus : TheoryPlus := by
  have := Carry.enamel
  have := Carry.of_enamel
  have := Digit.api
  have := Marking.transportAPI
  have := Reel.paintAPI
  have := Reel.ReturningAPI.proved
  have := Meters.haveTheater
  have := First.bx
  have := QevalAPI.proved
  have := descentAPI
  have := Selection.bundle
  exact assembly

theorem theory : Theory := theoryPlus.theory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
