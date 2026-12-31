module

public import OAI.NumberTheory.Langlands.BlochKato.Fresh
public import OAI.NumberTheory.Langlands.BlochKato.Square.Studio

/-!
# Ambient external lattice on the fresh wires
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

abbrev Ext := (W.fresh.space.pred Mat.one)ᵒᵈ

end OAI.NumberTheory.Langlands.BlochKato.World

namespace OAI.NumberTheory.Langlands.Mark
open ArithmeticIntersections.Packet

instance {L : Type*} [MulAction Sym L] [MulAction Circuit L] [Compatible L] :
    Compatible Lᵒᵈ where
  conj g c d h x := Compatible.conj g c d h (OrderDual.ofDual x)
  rename s hs hm g hg c h x := Compatible.rename s hs hm g hg c h (OrderDual.ofDual x)

end OAI.NumberTheory.Langlands.Mark
