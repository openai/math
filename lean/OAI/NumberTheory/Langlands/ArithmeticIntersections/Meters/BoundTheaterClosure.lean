module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.BoundTheater
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TheaterProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Concert

/-!
# Thermal realization, prescribed OC version exported for use in the EC step
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped Troupe

theorem haveBoundTheater : HaveBoundTheater := by
  obtain ⟨v,_,kit⟩ := haveTroupe
  exact boundTheaterProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
