module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Spend
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Renew
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sample
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Perch
import OAI.NumberTheory.Langlands.BlochKato.Price.KioskClosure

/-!
# Wallet lower theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

theorem lowerAPI : LowerAPI :=
  renew exchangeAPI (probes ladder)

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
