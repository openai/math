module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EmberTheory.Ember
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EmberProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyClosure

/-!
# Step-profile tiny-energy theory (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem emberTheory : EmberTheory := by
  have := tinyTheory.{0}
  exact emberTheory_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
