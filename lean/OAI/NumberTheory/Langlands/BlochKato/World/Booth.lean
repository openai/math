module

public import OAI.NumberTheory.Langlands.BlochKato.Fresh
public import OAI.NumberTheory.Langlands.BlochKato.Spines
public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic
public import OAI.NumberTheory.Langlands.BoothUnit

/-!
# Spines delivered in a World

They exist on the fresh wires and extend to
all epochs there. Any finite-prime corner may be opened.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

/-- The spine data of a world (see also the window comparison requirement). -/
structure Data (T : Surface (C.G k)) where
  payload : Square.Payload W.slots T.score
  stagePayload : Square.Payload W.stage.slots T.score
  finite : T.goodᶜ.Finite
  spines : Spines T W.slots
  opening (p : T.good) : Nonempty (spines.Opening p)
  ambient : Spines T W.stage.slots
  extends_axis (x) (P) :
    ambient.axis x (P.reindex Subtype.val) =
      (spines.axis x P).map W.fresh.emb.toHom
  /-- Axis position avoids active slots. -/
  active (x) : (ambient.axis x).Onto 0

end OAI.NumberTheory.Langlands.BlochKato.World

end

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

open Section

/-- The square studio in a world (see also the window comparison requirement). -/
structure Booth (T : Surface (C.G k)) [Square.Gated W.fresh.space] extends W.Data T where
  F : Fam T.D
  [scene : Scene F]
  [gates : Gates F]
  studio : Square.Studio W.slots spines.axis F

attribute [instance] Booth.scene Booth.gates

variable {W} [Square.Gated W.fresh.space]
  {T : Surface (C.G k)} (b : W.Booth T)

abbrev Booth.viewer : Square.Viewer W.slots b.F := b.studio.viewer

end OAI.NumberTheory.Langlands.BlochKato.World

end
