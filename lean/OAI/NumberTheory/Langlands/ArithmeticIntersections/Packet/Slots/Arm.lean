module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpRules
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaRaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# The passive arm of a triangle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable [Zoom] {B C : Ivl (zoom S 1)}

abbrev wing (A : Slots G ι S) (P : Chart G ι) (B : Ivl (zoom S 1)) :=
  (A.obj P).amp B

abbrev raised (A : Slots G ι S) (P Q : Chart G ι) (B : Ivl (zoom S 1)) :=
  (A.box P Q).ampSub B

structure Arm (A : Slots G ι S) (P Q : Chart G ι) (B : Ivl (zoom S 1)) :
    Prop extends A.Generated where
  pq : Apart P Q
  bp : Apart B P
  bq : Apart B Q
  bare : B.Bare

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

lemma Mobile.dzo (m : A.Mobile) {α : Type*} [MulAction Sym α] {x : α} (d : Apart x P) :
    Apart x (A.zObj 1 P) :=
  (m.apart_obj d).stdIvl

lemma Mobile.dzs (m : A.Mobile) {α : Type*} [MulAction Sym α] {x : α} (d : Apart x P) (X) :
    Apart x (A.zObj 1 P, (A.slot P X).map (zStd 1)) :=
  (m.dzo d).prod ((m.apart_slot d X).stdCut)

end

namespace Arm

variable (h : A.Arm P Q B)
include h

lemma ok : (A.box P Q).AmpOK B :=
  ⟨h.bare, (h.mobile.apart_obj h.bp).tensorI (h.mobile.apart_obj h.bq)⟩

lemma dtri (f) : Apart B (A.tri P Q f) :=
  Apart.tri h.mobile h.bp h.bq _

lemma dzpq : Apart (A.zObj 1 P) (A.zObj 1 Q) :=
  h.mobile.dzo (h.mobile.dzo h.pq.symm).symm

lemma dw : Apart Q (A.wing P B) :=
  (h.mobile.dzo h.pq.symm).tensorI h.bq.symm

lemma dwi (X) : Apart Q ((A.obj P).ampSub B (A.slot P X)) :=
  (h.mobile.dzo h.pq.symm).rectK h.bq.symm
    (h.mobile.dzs h.pq.symm X).snd h.bq.symm.hiK

lemma align : (A.box P Q).amp B = A.wing P B ⊗ᵥ A.zObj 1 Q := by
  rw [Ivl.amp, box, Ivl.map_tensor]
  exact Ivl.tensor_right_comm (A.bare_zObj ..) h.bare h.dzpq
    (h.mobile.dzo h.bp).symm (h.mobile.dzo h.bq).symm

lemma has {X} (hx : (A.box P Q).Has X) :
    (A.wing P B ⊗ᵥ A.zObj 1 Q).Has (A.raised P Q B X) := by
  rw [← h.align]
  exact hx.ampSub B

lemma lo :
    A.raised P Q B (A.box P Q).lo = (A.wing P B ⊗ᵥ A.zObj 1 Q).lo := by
  rw [raised, Ivl.ampSub_lo, h.align]

lemma rect (X Y) : A.raised P Q B (A.rect P Q X Y) =
    (A.wing P B).rect (A.zObj 1 Q)
      ((A.obj P).ampSub B (A.slot P X)) ((A.slot Q Y).map (zStd 1)) := by
  rw [raised, Ivl.ampSub, box, Slots.rect, Ivl.map_tensor, Cut.map_rect]
  exact Ivl.rect_right_comm ((h.mds.has_slot P X).map _) ((h.mds.has_slot Q Y).map _) B.has_hi
    (A.bare_zObj ..) h.bare
    (h.mobile.dzs (h.mobile.dzs h.pq.symm X).symm Y)
    (h.mobile.dzs (h.bp.symm.prod h.bp.symm.hiK).symm X).symm
    (h.mobile.dzs (h.bq.symm.prod h.bq.symm.hiK).symm Y).symm

lemma span (hr : B.rk = ZRank.m 1) {f : Profile G} {X : Cut (zoom S 1)}
    (lo : (A.wing P B ⊗ᵥ A.zObj 1 Q).lo ≤ X)
    (tile : ∀ i s t, Test f s t → A.raised P Q B (A.tile P Q i s t) ≤ X) :
    A.raised P Q B (A.tri P Q f) ≤ X := by
  classical
  rw [← Cut.gap_nonpos]
  by_contra! hn
  obtain ⟨r, rp, hgap⟩ := ZRank.exists_pos_lead_lt hn
  suffices (A.box P Q).size (A.tri P Q f) ≤ (A.box P Q).size (A.tri P Q f) - r by linarith
  apply A.size_tri_le
  intro κ _ i s t test
  let L k := A.tile P Q (i k) (s k) (t k)
  have bound (K : Finset κ) : Apart B ((A.box P Q).lo ⊔ K.sup L) ∧
      A.raised P Q B ((A.box P Q).lo ⊔ K.sup L) ≤ X := by
    induction K using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, sup_bot_eq, h.lo]
      exact ⟨h.ok.apart.loK, lo⟩
    | @insert k K _ ih =>
      have d : Apart B (L k) :=
        (h.mobile.apart_obj h.bp).rectK (h.mobile.apart_obj h.bq)
          (h.mobile.apart_slot h.bp _) (h.mobile.apart_slot h.bq _)
      rw [Finset.sup_insert, sup_left_comm, raised, Ivl.ampSub_sup _ h.bare d ih.1]
      exact ⟨d.supK ih.1, sup_le (tile _ _ _ (test k)) ih.2⟩
  have pair : Apart B (A.sampler P Q i s t) ∧ A.raised P Q B (A.sampler P Q i s t) ≤ X :=
    bound Finset.univ
  rw [le_sub_comm, ← inf_eq_right.mpr (A.sampler_le_tri P Q i test),
    ← (A.box P Q).gap_eq_size_sub_size, ← ZRank.lead_le_lead (k := 1)]
  apply hgap.le.trans
  have lower := Cut.gap_anti_right pair.2 (A.raised P Q B (A.tri P Q f))
  unfold raised at lower
  rwa [h.ok.gap (A.has_tri ..) (A.has_menu ..) (h.dtri _) pair.1, hr,
    ← pow_one (ZRank.m 1)] at lower

lemma dzw : Apart (A.zObj 1 Q) (A.wing P B) :=
  (h.mobile.dzo h.dw.symm).symm

end Arm

structure Ferry (A : Slots G ι S) (Q P : Chart G ι) (B : Ivl (zoom S 1))
    (R : Chart G ι) (C : Ivl (zoom S 1)) (a : Cut (zoom S 1)) : Prop where
  src : A.Arm P Q B
  tgt : A.Arm R Q C
  apart : Apart Q a
  hom : a.Hom (A.wing P B) (A.wing R C)
  carries (f : Profile G) :
    ((A.wing P B).wk (A.wing R C) a (A.zObj 1 Q)).image
      (A.raised P Q B (A.tri P Q f)) ≤ A.raised R Q C (A.tri R Q f)

variable {a b : Cut (zoom S 1)}

lemma Ferry.seq {P' : Chart G ι} {D : Ivl (zoom S 1)} (h : A.Ferry Q P B R C a)
    (k : A.Ferry Q R C P' D b) : A.Ferry Q P B P' D (a ≫ₖ b) := by
  refine ⟨h.src, k.tgt, h.apart.seqK k.apart, h.hom.seq k.hom, fun f => ?_⟩
  rw [h.hom.rel.wk_seq k.hom.rel (A.bare_zObj ..) h.src.dzw k.src.dzw k.tgt.dzw
    (h.src.mobile.dzo h.apart.symm).symm (h.src.mobile.dzo k.apart.symm).symm, Cut.image_seq]
  exact le_trans (Cut.image_mono_right (h.carries f)) (k.carries f)

lemma Ferry.of_slot (h : A.Arm P Q B) (k : A.Arm R Q C)
    (hr : B.rk = ZRank.m 1) (d : Apart Q a)
    (ha : a.Hom (A.wing P B) (A.wing R C))
    (slot : ∀ X, a.image ((A.obj P).ampSub B (A.slot P X)) ≤
      (A.obj R).ampSub C (A.slot R X)) :
    A.Ferry Q P B R C a := by
  refine ⟨h, k, d, ha, fun f => ?_⟩
  have hw := ha.wk (A.bare_zObj ..) h.dzw k.dzw (h.mobile.dzo d.symm).symm
  have ht := k.has (A.has_tri _ _ f)
  rw [hw.image_le_iff (h.has (A.has_tri ..)) ht]
  refine h.span hr (hw.rel.rev.has_image _).1 ?_
  intro i s t test
  rw [← hw.image_le_iff (h.has (A.has_tile ..)) ht]
  apply le_trans _ ((A.box R Q).ampSub_mono C (A.tile_le_tri R Q i test))
  change _ ≤ A.raised R Q C _
  rw [tile, tile, h.rect, k.rect,
    ha.image_rect ((h.mds.has_slot ..).ampSub B) ((h.mds.has_slot ..).map _) (A.bare_zObj ..)
      (h.mobile.dzs h.dw.symm _).symm (h.mobile.dzs k.dw.symm _).symm
      (h.mobile.dzs d.symm _).symm (h.mobile.dzs (h.dwi _).symm _).symm]
  exact Ivl.rect_mono _ _ (slot _) le_rfl

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
