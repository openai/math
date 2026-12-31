module

public import OAI.NumberTheory.Langlands.BlochKato.World.Aligned
public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.ReelRoll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots

/-!
# World validity
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

structure Valid (S : Roll K) : Prop extends W.Aligned where
  tallies : Square.Tallies (C.score S k) W.stage.slots.number

end OAI.NumberTheory.Langlands.BlochKato.World
