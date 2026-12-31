module

public import OAI.NumberTheory.Langlands.SeamRecovery
import OAI.NumberTheory.Langlands.Charts.Bridge
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.DyadicKMClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.Rel

/-! Closure for recovery of a local system from seam prices. -/

public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

attribute [local instance]
  Charts.Volume.quad LMS.dichotomyAPI LMS.dyadicKMAPI LMS.completionTheory LMS.relTheory

universe u

theorem recoveryAPI : RecoveryAPI.{u} := by
  have := Charts.Price.bridge.{u} LMS.convolutionAPI
  exact Charts.Price.recoveryAPI

end OAI.ArithmeticGeometry.Langlands
