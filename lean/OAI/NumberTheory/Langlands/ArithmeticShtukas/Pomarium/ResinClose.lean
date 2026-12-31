module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.ResinGoal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Resin
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.CloseOpening

/-! Activation of Resin. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open LatticeModifications

public theorem resinLaw : ResinLaw := by
  have := Cache.PlusLaw.proved
  exact Resin.activation

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
