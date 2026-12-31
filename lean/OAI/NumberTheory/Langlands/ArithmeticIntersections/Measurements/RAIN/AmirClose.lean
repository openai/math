module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stature
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir.Amplify
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Amir.Stairs

/-!
Amir assembly.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

theorem amir : Amir := by
  exact Amir.done

theorem stature [Literal.Helpers] : StatureAPI := by
  exact Amir.stairs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
