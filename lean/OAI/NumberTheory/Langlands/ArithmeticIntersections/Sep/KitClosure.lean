module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fork.Kit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fork.Calculus
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure

/-!
# Closure: fork kit
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

theorem forkKit : Fork.Kit := by
  let := LMS.dichotomyAPI.{0}
  exact Fork.kit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
