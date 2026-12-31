module

public import OAI.NumberTheory.Langlands.BlochKato.Air.AirAPI
import OAI.NumberTheory.Langlands.BlochKato.Phi.AirBridge
import OAI.NumberTheory.Langlands.BlochKato.Phi.KitClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Closure of the Air formula
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Air

theorem api : API := by
  have := Phi.kit
  exact Phi.air (fun _ => inferInstance)

end OAI.NumberTheory.Langlands.BlochKato.Air
