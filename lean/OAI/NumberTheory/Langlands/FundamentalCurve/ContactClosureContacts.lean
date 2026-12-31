module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProofContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureLevels
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MomentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

/-! Closure target: contacts and overlaps. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem HaveMixed.proved : HaveMixed := by
  exact @Contact.contactsMixed artinLevelAPI HaveStabCompat.proved prelimTheory archTheory
    HaveContactDepth.proved haveWave Contact.Legwork.proved argument_grade

theorem HaveContact.proved : HaveContact :=
  HaveMixed.proved.toHaveContact

end OAI.NumberTheory.Langlands.FundamentalCurve
