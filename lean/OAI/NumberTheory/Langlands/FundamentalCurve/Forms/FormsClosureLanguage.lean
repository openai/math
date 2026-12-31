module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureComponent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.PreOmega
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CAction.CActionGlue

/-!
# Availability of the raw language
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

variable (k : Type) [Field k]

theorem clockRead : ClockRead k := by
  have := haveComponent k
  exact haveClockRead k

theorem haveOmega [Points k] : HaveOmega k := by
  exact PreOmega.finish k (PreOmega.coeff k).compat_toSheafify
