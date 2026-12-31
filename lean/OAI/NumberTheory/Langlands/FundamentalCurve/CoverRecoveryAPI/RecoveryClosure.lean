module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRecovery
import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.VisibilityAPI.Visibility
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem CoverRecoveryAPI.proved : CoverRecoveryAPI := by
  exact @coverRecovery_of_apis SingleLevelActionAPI.proved Arith.HaveTiltTrick.proved
    Jet.SetupAPI.proved Jet.MotionAPI.proved Jet.VisibilityAPI.proved Arith.TangentAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
