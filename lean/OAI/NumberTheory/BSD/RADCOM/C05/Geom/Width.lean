module

public import OAI.NumberTheory.ShaFiniteness.Direct.Mix
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Blocks

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

/-- Unnormalized charge width. -/
def width (x : F L) (s : ι → ℝ) : ℝ :=
  -pair x (b.flag s) - pair x (b.flag (-s))

end OAI.NumberTheory.ShaFiniteness.Blocks
