module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.Digit.Closure

/-!
# Provider of the framed API
-/

public section
namespace OAI.NumberTheory.Langlands.Fr

theorem API.proved (p : ℕ) [Fact p.Prime] : API p := by
  let := Digit.api
  exact Fr.api p

end OAI.NumberTheory.Langlands.Fr
