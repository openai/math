module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Seeds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.ExitSeed

/-! Closure for seeds. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

theorem seedAPI : SeedAPI := by
  have := escapeAPI
  apply seedAPI_of_escapes
  intro O _ _ r I
  exact EscapeAPI.escapes r (Z := fun _ => True) (by unfold Zone.Stable; intros; trivial)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
