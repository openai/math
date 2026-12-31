module

public import OAI.NumberTheory.Langlands.EN.Flips.Flip
public import OAI.NumberTheory.Langlands.EN.Replication
public import OAI.NumberTheory.Langlands.EN.SwapBound

/-!
# Swap test under replication

Quantitative criterion to recognize close-to-split states.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab Filter

class RepSwapResults : Prop where
  swapBound_of_repApprox {K V} {W : World K V} {s b F}
      (h : RepApprox W s b F) (p : RefSite V) (hp : p ∈ s) :
    SwapBound (W.geo p)

  swapBound_of_flips {K ι} {G : Geo K} {l : Filter ι} {m : ι → Motion G}
      (hf : Flips l m) : SwapBound G

export RepSwapResults (swapBound_of_repApprox swapBound_of_flips)

end OAI.NumberTheory.Langlands.EN
