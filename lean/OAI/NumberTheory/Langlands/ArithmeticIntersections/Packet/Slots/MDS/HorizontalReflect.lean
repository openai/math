module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Restriction reflection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : UnitPP ℝ} {A : Slots G ι S} {P Q : Chart G ι} {a b : Cut S}

namespace MDS

open Langlands

variable (h : A.MDS)
include h

lemma slot_disjoint {X F : MP G ι} (hd : Disjoint X F)
    (he : X.mass + F.mass ≤ Q.width) :
    A.slot Q X ⊓ A.slot Q F = (A.obj Q).lo := by
  rw [← h.slot_inf Q ((MP.mass_sup_le_add ..).trans he), hd.eq_bot]
  exact A.slot_zero Q

lemma slot_spans {x : Cut S} (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hslot : ∀ f : Profile G, f.mass < δ → A.slot P (Finsupp.single i f) ≤ x) :
    (A.obj P).hi ≤ x := by
  have hs : ∀ f : Profile G, A.slot P (Finsupp.single i f) ≤ x :=
    small_induction hδ (by intros; rw [MP.single_sup,h.slot_sup]; exact sup_le ‹_› ‹_›) hslot
  obtain ⟨f,hf⟩ := exists_profile_mass G (le_max_right P.width 0)
  have e : P.width ≤ (Finsupp.single i f).mass := by rw [MP.mass_single,hf]; exact le_max_left ..
  rw [← (h.slot_full _).mpr e]
  exact hs _

open Pt

/-- If two horizontal maps agree modulo a slot, they agree on small slots
disjoint from that slot in the target. -/
lemma agree_slot (ha : A.Horizontal P Q a) (hb : A.Horizontal P Q b)
    {F X} (e : A.res Q F a = A.res Q F b)
    (hd : A.slot Q X ⊓ A.slot Q F = (A.obj Q).lo) :
    A.slot P X ≤ (a ⊓ b).dom := by
  intro x hx
  obtain ⟨y,hy⟩ := ha.hom.exists_output ((h.has_slot P X).2 hx)
  have hy' := ha.slot_le X (Cut.mem_image.mpr ⟨_,hx,hy⟩)
  have hxy : pair x y ∈ b ≫ₖ A.proj Q F := by
    rw [← res,← e]
    exact Cut.pair_mem_seq.mpr ⟨_,hy,Ivl.pair_mem_ident.mpr ⟨(h.has_slot Q X).2 hy',by simp⟩⟩
  obtain ⟨z,hz,hzy⟩ := Cut.pair_mem_seq.mp hxy
  have hz' := hb.slot_le X (Cut.mem_image.mpr ⟨_,hx,hz⟩)
  refine Cut.mem_dom.mpr ⟨y,hy,Cut.of_sub_mem_mulVal hz ?_⟩
  rw [hb.hom.mulVal, ← hd]
  exact ⟨sub_mem hy' hz', by rw [← neg_sub]; exact neg_mem hzy.2⟩

lemma res_inj [Infinite ι] (ha : A.Horizontal P Q a) (hb : A.Horizontal P Q b)
    {F : MP G ι} (hf : F.mass < Q.width) (e : A.res Q F a = A.res Q F b) :
    a = b := by
  have hr := ha.hom.rel.inf hb.hom.rel
  have hi : (a ⊓ b).Hom (A.obj P) (A.obj Q) := by
    refine ⟨hr, le_antisymm hr.dom_le ?_, le_antisymm ?_ hr.lo_le_mulVal⟩
    · obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset F.support
      apply h.slot_spans i (sub_pos.mpr hf)
      intro f hf'
      exact h.agree_slot ha hb e (h.slot_disjoint (MP.disjoint_single hi f).symm
        (by rw [MP.mass_single]; exact (lt_sub_iff_add_lt.mp hf').le))

    · rw [← ha.hom.mulVal]
      exact Cut.mulVal_mono inf_le_left
  exact (hi.eq_of_le ha.hom inf_le_left).symm.trans (hi.eq_of_le hb.hom inf_le_right)

lemma ontoAt (ha : A.Horizontal P Q a) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hslot : ∀ f : Profile G, f.mass < δ →
      a.image (A.slot P (Finsupp.single i f)) = A.slot Q (Finsupp.single i f)) :
    A.OntoAt P Q a i :=
  small_induction hδ (fun _ _ hf hg => by
    rw [MP.single_sup,h.slot_sup,h.slot_sup,ha.hom.image_sup (h.has_slot ..),hf,hg]) hslot


lemma ontoAt_res_iff (ha : A.Horizontal P Q a) {F : MP G ι} (hf : F.mass < Q.width)
    {i} (hi : i ∉ F.support) :
    A.OntoAt (P.cut F) (Q.cut F) (A.res Q F a) i ↔ A.OntoAt P Q a i := by
  refine ⟨fun hr => h.ontoAt ha i (sub_pos.mpr hf) fun f hsmall => ?_, fun h' =>
    h'.res ha h hi⟩
  let X := Finsupp.single i f
  change a.image (A.slot P X) = A.slot Q X
  have hX : Disjoint F X := MP.disjoint_single hi f
  have hX' : F.mass + X.mass ≤ Q.width := by
    unfold X
    rw [MP.mass_single,add_comm]
    exact (lt_sub_iff_add_lt.mp hsmall).le
  have he : a.image (A.slot P X) ⊔ A.slot Q F = A.slot Q X ⊔ A.slot Q F := by
    rw [← h.image_proj F (ha.hom.rel.has_image _),← h.image_proj F (h.has_slot Q X),
      ← Cut.image_seq, ← ha.proj_res h F, Cut.image_seq,
      h.proj_slot_of_disjoint P hX,h.proj_slot_of_disjoint Q hX]
    exact hr f
  have he' := congrArg (· ⊓ A.slot Q X) he
  rwa [sup_inf_assoc_of_le _ (ha.slot_le X), h.slot_disjoint hX hX',
    sup_of_le_left (ha.hom.rel.has_image _).1, inf_of_le_right le_sup_left] at he'

lemma good_res_iff (ha : A.Horizontal P Q a) {F : MP G ι} (hf : F.mass < Q.width) :
    A.Good (P.cut F) (Q.cut F) (A.res Q F a) ↔ A.Good P Q a :=
  ⟨fun hr => ⟨ha,(hr.infinite.sdiff F.support.finite_toSet).mono
    fun _ hi => (h.ontoAt_res_iff ha hf hi.2).mp hi.1⟩, fun h' => h'.res h F⟩

lemma hiso_res_iff [Infinite ι] (ha : A.Horizontal P Q a) {F : MP G ι}
    (hf : F.mass < Q.width) :
    A.HIso (P.cut F) (Q.cut F) (A.res Q F a) ↔ A.HIso P Q a := by
  refine ⟨fun hr => ?_, fun h' => h'.res h F⟩
  apply ((h.good_res_iff ha hf).mp hr.good).hiso h
  have he := hr.iso.rk_eq
  rw [h.rk_obj,h.rk_obj,Chart.width_cut,Chart.width_cut,
      max_eq_left (sub_nonneg.mpr hf.le)] at he
  have hlo := (le_max_left ..).trans he.le
  linarith

end MDS
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
