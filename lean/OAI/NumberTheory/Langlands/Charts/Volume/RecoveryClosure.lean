module

public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
import OAI.NumberTheory.Langlands.Charts.Volume.FromScore
import OAI.NumberTheory.Langlands.Charts.Bridge
import OAI.NumberTheory.Langlands.LMS.CompletionExists

/-! Closure for the one-sided PP recovery with polarization bounds. -/

public section

namespace OAI.NumberTheory.Langlands.Charts.Volume

attribute [local instance] quad LMS.completionTheory

theorem hasRealization : HasRealization := by
  exact hasRealization_of_quad

end OAI.NumberTheory.Langlands.Charts.Volume
