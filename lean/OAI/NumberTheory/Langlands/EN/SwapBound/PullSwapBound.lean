module

public import OAI.NumberTheory.Langlands.EN.PullSwap
public import OAI.NumberTheory.Langlands.EN.SwapBound

/-! # Swap tests after repetition -/

public section

namespace OAI.NumberTheory.Langlands.EN

theorem SwapBound.pull {K L : LabelKit} {G : Geo L} (h : SwapBound G) (F : KitFun K L) :
    SwapBound (G.pull F) := by
  rw [swapBound_iff] at h ⊢
  intro A B x
  rw [← dist_repeated₂, repeated₂_splitProj, dist_comm (push _ _), dist_swapFirst_pull,
      dist_comm _ (push _ _)]
  exact h _

end OAI.NumberTheory.Langlands.EN
