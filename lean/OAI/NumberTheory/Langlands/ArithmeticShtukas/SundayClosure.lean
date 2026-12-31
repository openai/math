module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunday
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.DayRights.Heat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Flights
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.RoundClosure

/-!
# SundayKit closure

-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications Lander

attribute [local instance] sprintKit roundKit

theorem sundayKit : SundayKit := by
  exact ⟨fun h => h.sunday
    (Timbral.flights _ _ _ h.mood.rent h.general)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas

