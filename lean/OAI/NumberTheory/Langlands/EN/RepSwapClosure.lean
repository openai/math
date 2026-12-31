module

public import OAI.NumberTheory.Langlands.EN.RepSwapAPI
import OAI.NumberTheory.Langlands.EN.RepApprox.RepSplit
import OAI.NumberTheory.Langlands.EN.FlipsProof

namespace OAI.NumberTheory.Langlands.EN

public theorem repSwapResults : RepSwapResults where
  swapBound_of_repApprox := RepApprox.swapBound
  swapBound_of_flips hf := by
    obtain ⟨_, rfl, _, h⟩ := FlipsProof.single_geo hf
    exact h.swapBound .gen trivial

end OAI.NumberTheory.Langlands.EN
