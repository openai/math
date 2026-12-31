module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Guild
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Staff
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird

/-! Staff activation at chamber. Via PIT closures. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

theorem haveGuild : Guild := by
  have := DayLaw.proved
  have := haveCastLaw
  have := PIT.openWater
  have := PIT.bareHand
  have := PIT.keystoneLaw
  have := PIT.Forge.burstLaw
  exact guild

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
