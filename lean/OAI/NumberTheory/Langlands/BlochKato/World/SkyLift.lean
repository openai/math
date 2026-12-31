module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.FilmPath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack

/-!
# Push axial films to ambient charts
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

abbrev high (W : World C k B E r s) : Cut W.fresh.space → Cut W.mega.space :=
  Cut.map W.fresh.emb.toHom

variable (W)

@[simp] lemma high_inf (x y) : W.high (x ⊓ y) = W.high x ⊓ W.high y := Cut.map_inf ..
@[simp] lemma high_sup (x y) : W.high (x ⊔ y) = W.high x ⊔ W.high y := Cut.map_sup ..

theorem high_obj (P : J) :
    (W.slots.obj P).map W.fresh.emb.toHom = W.stage.slots.obj (P.reindex Subtype.val) := by
  rw [Slots.map_obj, W.map_slots, Slots.obj_reindex]

theorem high_slot (P : J) (m) : W.high (W.slots.slot P m) =
    W.stage.slots.slot (P.reindex Subtype.val) (m.mapDomain Subtype.val) := by
  rw [high, Slots.map_slot, W.map_slots, Slots.slot_reindex]

theorem high_size (P : J) (x) :
    (W.stage.slots.obj (P.reindex Subtype.val)).size (W.high x) =
      (W.slots.obj P).size x := by
  rw [← W.high_obj]
  exact W.fresh.emb.size_map ..

theorem high_has (P : J) {x} (h : (W.slots.obj P).Has x) :
    (W.stage.slots.obj (P.reindex Subtype.val)).Has (W.high x) := by
  rw [← W.high_obj]
  exact h.map _

variable {W}

namespace Booth

theorem sky_pack_iff {u d} {P : Pack} : Sky u d (P.chart : J) ↔ P.wire ∉ u ∧ d < P.size := by
  simp [Sky]

theorem exists_zenith {u} (l : Local u) (d : ℝ) : ∃ P : Pack, Sky u d (P.chart : J) := by
  obtain ⟨Q,e,n⟩ := l.exists_width G Early (d+1)
  refine ⟨Q.pack, sky_pack_iff.mpr ⟨n, ?_⟩⟩
  unfold Chart.width at e
  linarith [Q.base.mass_nonneg]

namespace FilmPath

variable [HaveMarker] {b : W.Booth T} {i : Bool}
  {u : Set Wire} {d : ℝ} {c : T.Axis} {M : b.F.Model}
  {v : Chart (C.G k) Early → Cut W.fresh.space}
  (f : b.FilmPath i u d c M v)

include f

theorem high_in {P : Pack} (x : Sky u d (P.chart : J)) :
    (W.high (v P.chart)).In P.keys := by
  have h := W.high_has _ (f.has x)
  rw [Chart.reindex_chart, b.stagePayload.mds.obj_chart] at h
  exact Cut.le_axis.mp h.2

theorem high_rank [b.F.Sound] [Fam.AxisAPI] {P : Pack} (x : Sky u d (P.chart : J)) :
    (W.high (v P.chart)).rk = - M.charges i := by
  rw [← f.size x, ← W.high_size, Chart.reindex_chart, b.stagePayload.mds.obj_chart]
  simp [Ivl.size]

end FilmPath
end Booth
end World
end OAI.NumberTheory.Langlands.BlochKato
