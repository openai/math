module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalReindex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams.SlotConst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Sections and isomorphisms constant in a family of gauges
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set _root_.Filter Function Langlands.TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

namespace Slots

variable {G ι κ : Type} [TopologicalSpace G] [MeasurableSpace G]

section
variable {S U : PP Mat} (f : S.Hom U) {B : Slots G ι S} {P Q P' Q' : Chart G ι} {a : Cut S}

lemma Horizontal.pushFL (ha : B.Horizontal P Q a) :
    (B.map f).Horizontal P Q (a.map f) := by
  constructor
  · simpa only [map_obj] using ha.hom.map f
  intro X
  simpa only [Cut.map_image, map_slot] using Cut.map_mono f (ha.slot_le X)

lemma HIso.pushFL (ha : B.HIso P Q a) : (B.map f).HIso P Q (a.map f) :=
  ⟨ha.horizontal.pushFL f, Cut.map_rev .. ▸ ha.rev_horizontal.pushFL f⟩

lemma BiHorizontal.pushFL (ha : B.BiHorizontal P Q P' Q' a) :
    (B.map f).BiHorizontal P Q P' Q' (a.map f) := by
  constructor
  · simpa only [map_box] using ha.hom.map f
  · intro X
    simpa only [Cut.map_image, slotIn, Ivl.cyl, Cut.map_rect, map_obj, map_slot, map_obj_hi]
      using Cut.map_mono f (ha.left X)
  · intro X
    simpa only [Cut.map_image, slotIn, Ivl.cyl, Cut.map_rect, map_obj, map_slot, map_obj_hi]
      using Cut.map_mono f (ha.right X)

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {S : Space} {B : Slots G ι S} [B.DetectionLaws]

lemma BiHorizontal.returnFL (h : B.Seams) [Infinite κ]
    {σ : κ → ι} (hσ : Injective σ) {P Q P' Q' : Chart G κ} {a : Cut S}
    (hne : P.wire ≠ Q.wire) (hne' : P'.wire ≠ Q'.wire)
    (ha : (B.reindex σ).BiHorizontal P Q P' Q' a) :
    B.BiHorizontal (P.reindex σ) (Q.reindex σ) (P'.reindex σ) (Q'.reindex σ) a := by
  have hp : Apart (P.reindex σ) (Q.reindex σ) := Chart.apart_iff.mpr hne
  have hp' : Apart (P'.reindex σ) (Q'.reindex σ) := Chart.apart_iff.mpr hne'
  have hd := h.detects_reindex hσ
  have hm := ha.hom
  rw [box_reindex, box_reindex] at hm
  refine ⟨hm, hd.passive (B.bare_obj _) (B.bare_obj _) (h.mobile.apart_obj hp)
    (h.mobile.apart_obj hp') hm ?_, hd.passive (B.bare_obj _) (B.bare_obj _)
    (h.mobile.apart_obj hp.symm) (h.mobile.apart_obj hp'.symm) ?_ ?_⟩
  · rintro _ ⟨X,rfl⟩
    simpa only [slotIn,obj_reindex,slot_reindex] using ha.left X
  · rw [Ivl.tensor_comm, Ivl.tensor_comm (B.obj (Q'.reindex σ))]; exact hm
  · rintro _ ⟨X,rfl⟩
    simpa only [slotIn,obj_reindex,slot_reindex] using ha.right X

end Slots

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}

lemma freshScene [SatTheory] {T : Stage G ℝ S} (h : T.slots.Seams)
    {H : Set S.Gauge} (hs : GaugeSat S H) (hc : H.Countable)
    (i : ℝ) (hi : ∀ g ∈ H, ∃ j ≥ i, T.gauge j = g) :
    ∃ (U : Space) (B : Slots G (Iio i) U) (e : U.NomEmb S), B.Scene ∧
      B.map e.toHom = T.slots.reindex Subtype.val ∧ B.number = T.slots.number ∧
      ∀ g ∈ H, ∀ a : Cut U, g.Flat (a.map e.toHom) := by
  obtain ⟨B,hb,hm,hn⟩ := h.exists_const (κ := Iio i) H Subtype.val_injective (by
    intro g hg p k f
    obtain ⟨j,hj,rfl⟩ := hi g hg
    exact T.fresh p f (lt_of_lt_of_le k.property hj))
  refine ⟨_,B,_,⟨hb,hs.const hc⟩,hm,hn,fun g hg a => ?_⟩
  obtain ⟨α,e,x,rfl⟩ := a.exists_place
  rw [Cut.map_place, RawPP.Height.flat_place]
  exact Space.const_zero hg x

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

lemma re_chart {i : ℝ} {P : Chart G ℝ} (hp : P.Fresh i) :
    ∃ P' : Chart G (Iio i), P'.reindex Subtype.val = P :=
  Chart.exists_reindex Subtype.val_injective (fun _ hx => ⟨⟨_,hp _ hx⟩,rfl⟩)

lemma re_mp {i : ℝ} {X : MP G ℝ} (h : X.Fresh i) :
    ∃ X' : MP G (Iio i), X'.mapDomain Subtype.val = X :=
  ⟨_, Finsupp.mapDomain_comapDomain _ Subtype.val_injective X
    (fun _ hx => ⟨⟨_,h _ hx⟩,rfl⟩)⟩
end

public theorem flatIso_of_detection [SatTheory] [Detection] : FlatIso where
  iso T h i hs P Q hp hq he := by
    obtain ⟨P,rfl⟩ := re_chart hp
    obtain ⟨Q,rfl⟩ := re_chart hq
    rw [Chart.width_reindex, Chart.width_reindex] at he
    obtain ⟨U,B,e,b,em,_,fl⟩ :=
      freshScene h hs (countable_singleton _) i (by rintro _ rfl; exact ⟨i,le_rfl,rfl⟩)
    obtain ⟨a,ha⟩ := b.exists_iso he
    have hm := ha.pushFL e.toHom
    rw [em] at hm
    exact ⟨_, (h.hiso_reindex_iff Subtype.val_injective).mp hm, fl _ rfl a⟩

/-- In a gauge-saturated stage (e.g. after ultrapower),
for given fresh packets and cuts, obtain a packet section killing the triangle,
flat simultaneously on the given family of later gauges. -/
public theorem Stage.flat_section [T2Space G] [SecondCountableTopology G]
    [SatTheory] [Detection] [SectionTheory] (T : Stage G ℝ S) (h : T.slots.Seams)
    {H : Set S.Gauge} (hs : GaugeSat S H) (hc : H.Countable)
    (i : ℝ) (hi : ∀ g ∈ H, ∃ j ≥ i, T.gauge j = g)
    {P Q : Chart G ℝ} {X Y : MP G ℝ} (hp : P.Fresh i) (hq : Q.Fresh i)
    (hx : X.Fresh i) (hy : Y.Fresh i) (hne : P.wire ≠ Q.wire)
    {f : Profile G} (hd : X.mass < P.width) (he : Y.mass < Q.width)
    (hw : T.slots.number f X.mass Y.mass < X.mass * Y.mass) :
    ∃ a, T.slots.BiHorizontal P Q (P.cut X) (Q.cut Y) a ∧
      a.ran = (T.slots.box (P.cut X) (Q.cut Y)).hi ∧ T.slots.tri P Q f ≤ a.ker ∧
      ∀ g ∈ H, g.Flat a := by
  obtain ⟨P,rfl⟩ := re_chart hp
  obtain ⟨Q,rfl⟩ := re_chart hq
  obtain ⟨X,rfl⟩ := re_mp hx
  obtain ⟨Y,rfl⟩ := re_mp hy
  obtain ⟨U,B,e,b,em,en,fl⟩ := freshScene h hs hc i hi
  rw [← en] at hw
  simp only [MP.mass_mapDomain, Chart.width_reindex] at hd he hw
  change P.wire ≠ Q.wire at hne
  obtain ⟨a,ha,hr,hk⟩ := b.exists_section hne f X Y hd he hw
  have hm := ha.pushFL e.toHom
  rw [em] at hm
  rw [← Chart.reindex_cut, ← Chart.reindex_cut]
  refine ⟨_, hm.returnFL h Subtype.val_injective hne hne, ?_, ?_, fun g hg => fl _ hg _⟩
  · rw [← Cut.map_ran, hr, B.map_box_hi, em, T.slots.box_reindex]
  · have hle := Cut.map_mono e.toHom hk
    rw [B.map_tri e.cut_isometry.continuous, Cut.map_ker, em,
      h.toGenerated.tri_reindex Subtype.val_injective hne] at hle
    exact hle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
