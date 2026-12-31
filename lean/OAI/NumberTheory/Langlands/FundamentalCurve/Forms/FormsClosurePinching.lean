module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsPinching
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.OrchardProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Assemble

/-!
# Pinching on any equipped desk
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

public theorem havePinching (k : Type) [Field k] [Uncountable k]
    [Points k] [Points.HeightAPI k] [Points.AccessAPI k]
    [HaveOmega k] [RatPSD.StepAction] : Pinching k := by
  have := haveComponent k
  have := clockRead k
  have := Measured.haveAudience k
  exact pinching

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
