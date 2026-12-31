module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator.SpectatorPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Model
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongTestAPI.StrongTestClosure

/-! Closure for the spectator API. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator

theorem modelAPI : ModelAPI := by
  let := Elim.wrapAPI
  let := wireLiftAPI
  have := StrongTestAPI.proved
  exact modelAPI_of_lifting

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spectator
