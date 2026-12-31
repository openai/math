module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Orchard
public import OAI.NumberTheory.Langlands.BlochKato.Tendril
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ReelTest

/-!
# Finish kit validity and small-system construction (D5)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}] [BasicAPI]
  [E.Valid]
  [AxisAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [BT.AptAPI.{0}] [Scope.SunAPI] [DivisorTheory] [TransverseAPI] [PastureAPI]

theorem Lit.orchard {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h) : b.Orchard h := by
  have := b.sound
  have := b.payload.toScene.divisorAlgebra
  have aff := (b.radar_spec l.score).1.affine
  have past (i p) : b.Pasture i p (b.grove i p) :=
    (b.trellis i p l.shadow).pasture
      (b.F.valid_axisScope (T.far_nonneg i p) b.F.free (T.deg_far_pos i p)) aff
  have spr (i p) := PastureAPI.spring l (past i p)
  obtain ⟨x,y⟩ := b.kit_valid' l.score l.heat (fun i p => (spr i p).far)
  exact ⟨l, ⟨x,y⟩, past, spr⟩

omit [HaveMarker] [BasicAPI] in
theorem lampsBuild : LampsAPI where
  valid l := l.orchard.kit

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
