module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A2Law
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A1Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Armory
import OAI.NumberTheory.Langlands.ContactSumClosure

/-!
# A2 closure

Gambit and Archive existence.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

theorem a2Law : A2Law := by
  have : LocalContactSum := localContactSum
  constructor
  intros
  exact armory ‹_› (fort ‹_› ‹_›)

