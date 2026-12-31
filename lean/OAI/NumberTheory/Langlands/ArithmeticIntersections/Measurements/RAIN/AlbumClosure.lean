module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Apply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.ProcessClosure

/-!
# Vertical comparison on literal pages
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

theorem album : AlbumClaim := by
  let := Literal.helpers
  let := Literal.dagTheorem
  let := Oscillator.process
  exact @toAlbum _ _ (@jensen)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
