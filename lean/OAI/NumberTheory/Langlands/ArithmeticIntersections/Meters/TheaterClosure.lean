module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Theater
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.TheaterProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Concert

/-!
# Thermal realization, small version exported for use in the EC step
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped Troupe

theorem haveTheater : HaveTheater := by
  obtain ⟨v,_,kit⟩ := haveTroupe
  exact theaterProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
