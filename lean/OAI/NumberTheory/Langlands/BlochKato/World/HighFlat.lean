module

public import OAI.NumberTheory.Langlands.BlochKato.World.SkyLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Chart.Dawn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalMap

/-!
# High slots are flat, fresh graph transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "J" => Chart G Early

theorem high_flat (W : World C k B E r s) (x) :
    (W.stage.gauge 0).Flat (W.high x) := by
  obtain ⟨_,_,a,rfl⟩ := x.exists_place
  rw [high, Cut.map_place, RawPP.Height.flat_place]
  exact Space.const_zero (Set.mem_singleton _) a

namespace Data

variable (b : W.Data T)
  [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
include b

theorem iso {P Q : J} {α : Type} [MulAction Packet.Sym α] {x : α}
    (p : Apart x P) (q : Apart x Q) (w : P.width = Q.width) :
    ∃ R, W.stage.slots.HIso P.dawn Q.dawn R ∧ (W.stage.gauge 0).Flat R ∧ Apart x R := by
  obtain ⟨r',i,d⟩ := b.payload.toScene.fresh_iso p q w
  have f := i.map W.fresh.emb.toHom
  rw [W.map_slots] at f
  exact ⟨_, (b.stagePayload.toSeams.hiso_reindex_iff Subtype.val_injective).mp f,
    W.high_flat _, by simpa using d⟩

end Data
end World
end OAI.NumberTheory.Langlands.BlochKato
