module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.Results.WP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WPOrigin

/-!
Main closure through W and P.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP

theorem complete : ∃ s : VerticalSystem, @Results s := by
  obtain ⟨s,h,_⟩ := WPOrigin.source
  exact ⟨s,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP
