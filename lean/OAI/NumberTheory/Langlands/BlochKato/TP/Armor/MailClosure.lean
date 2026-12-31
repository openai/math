module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mail
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.MailWorks
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A1Closure
import OAI.NumberTheory.Langlands.ContactSumClosure

/-!
# Mail closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

theorem mailLaw : MailLaw := by
  have : LocalContactSum := localContactSum
  constructor
  intros
  exact armoryPlus ‹_› (fort ‹_› ‹_›)
