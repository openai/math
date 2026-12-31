module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HorizontalLockAPI.LockAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.LockProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI.CueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections FundamentalCurve

public theorem HorizontalLockAPI.proved : HorizontalLockAPI := by
  exact @horizontalLockAPI TowerCompletionAPI.proved artinLevelAPI TransitionAPI.proved
    SingleLevelActionAPI.proved Arith.EvalRank.proved GLift.CueAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas
