module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ComparisonInput
import OAI.NumberTheory.Langlands.FundamentalCurve.SameLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.Pitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem SameLevelAPI.proved : SameLevelAPI := by
  exact @sameLevel_of_action SingleLevelActionAPI.proved

public theorem ActionPitchAPI.proved : ActionPitchAPI := by
  exact @actionPitch_of_apis SingleLevelActionAPI.proved Arith.HaveTiltTrick.proved
    Jet.SetupAPI.proved Jet.MotionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
