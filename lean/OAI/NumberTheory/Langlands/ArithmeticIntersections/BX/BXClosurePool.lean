module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.EditionPool
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.EnamelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.SelectionBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TheaterClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.CarryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureBX
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI.QevalClose
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.TransportClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.InkAPI.Ink

/-! # BX edition pool closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

theorem inkAPI : InkAPI := by
  have := Carry.enamel
  have := Digit.api
  have := Marking.transportAPI
  have := Reel.paintAPI
  have := Reel.ReturningAPI.proved
  have := First.bx
  have := QevalAPI.proved
  have := descentAPI
  have := Selection.bundle
  exact ink

theorem editionPoolAPI : Mixed.EditionPoolAPI := by
  have := Meters.haveTheater
  have := inkAPI
  exact editionPool

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
