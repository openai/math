module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic

/-!
# Compatible kernels of translates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {x y z : Cut S}

/-- Isomorphic packets with subobjects compatible under all horizontal isomorphisms. -/
structure Compatible (A : Slots G ι S) (P : Chart G ι) (x : Cut S)
    (Q : Chart G ι) (y : Cut S) : Prop where
  left : (A.obj P).Has x
  right : (A.obj Q).Has y
  exists_iso : ∃ a, A.HIso P Q a
  image {a : Cut S} : A.HIso P Q a → a.image x = y

namespace Compatible

section
omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma symm (e : A.Compatible P x Q y) : A.Compatible Q y P x where
  left := e.right
  right := e.left
  exists_iso := e.exists_iso.elim fun _ ha => ⟨_,ha.rev⟩
  image hu := by rw [← e.image hu.rev,hu.iso.image_rev_image e.left]


lemma map (e : A.Compatible P x Q y) (hu : A.HIso Q R a) :
    A.Compatible P x R (a.image y) where
  left := e.left
  right := hu.hom.rel.has_image y
  exists_iso := e.exists_iso.elim fun _ hv => ⟨_,hv.seq hu⟩
  image hv := by
    rw [← e.image (hv.seq hu.rev),Cut.image_seq,
      hu.iso.image_rev_image (hv.hom.rel.has_image x)]

lemma trans (e : A.Compatible P x Q y) (f : A.Compatible Q y R z) :
    A.Compatible P x R z := by
  obtain ⟨u,hu⟩ := f.exists_iso
  rw [← f.image hu]
  exact e.map hu

lemma arrow {W} (e : A.Compatible W x P a.ker)
    (ha : A.Horizontal P Q a) (hb : A.Horizontal R T b)
    (i : A.ArrowIso P Q a R T b) : A.Compatible W x R b.ker := by
  obtain ⟨u,v,hu,hv,i⟩ := i
  rw [← ArrowIso.ker_image hu hv i ha hb]
  exact e.map hu

end

lemma eq (e : A.Compatible P x P y) (h : A.MDS) : x = y :=
  e.left.image_ident.symm.trans (e.image (h.hiso_ident P))

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private lemma image_ker_iff {u} (hu : A.HIso P R u)
    (ha : A.Horizontal P Q a) (hb : A.Horizontal R T b) :
    u.image a.ker = b.ker ↔ a.ker = (u ≫ₖ b).ker := by
  rw [Cut.ker_seq]
  constructor
  · intro e; rw [← e, hu.iso.rev_image_image ha.hom.rel.has_ker]
  · intro e; rw [e, hu.iso.image_rev_image hb.hom.rel.has_ker]

variable [Infinite ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h
variable {F X : MP G ι}

lemma res_iff (ha : A.Good P Q a) (hb : A.Good R T b)
    (hq : F.mass < Q.width) (ht : F.mass < T.width) :
    A.Compatible (P.cut F) (A.res Q F a).ker (R.cut F) (A.res T F b).ker ↔
      A.Compatible P a.ker R b.ker := by
  have hp := hq.trans_le (ha.width_le h.mds ((MP.mass_nonneg _).trans_lt hq))
  have hr := ht.trans_le (hb.width_le h.mds ((MP.mass_nonneg _).trans_lt ht))
  have ha' := ha.horizontal.res h.mds F
  have hb' := hb.horizontal.res h.mds F
  have iff {u} (hu : A.HIso P R u) :
      (A.res R F u).image (A.res Q F a).ker = (A.res T F b).ker ↔ u.image a.ker = b.ker := by
    rw [image_ker_iff hu ha.horizontal hb.horizontal,
      image_ker_iff (hu.res h.mds F) ha' hb', ← h.mds.res_seq hb.horizontal,
      ha.res_ker_eq h (hu.seq_good hb) hq ht]
  constructor
  · intro e
    obtain ⟨v,hv⟩ := e.exists_iso
    obtain ⟨u,hu,-⟩ := h.extensible.lift_iso hp hr hv
    exact ⟨ha.hom.rel.has_ker,hb.hom.rel.has_ker,⟨_,hu⟩,
      fun hw => (iff hw).mp (e.image (hw.res h.mds F))⟩
  · intro e
    obtain ⟨u,hu⟩ := e.exists_iso
    refine ⟨ha'.hom.rel.has_ker,hb'.hom.rel.has_ker,⟨_,hu.res h.mds F⟩, ?_⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := h.extensible.lift_iso hp hr hv
    exact (iff hw).mpr (e.image hw)

omit [Infinite ι] [A.DetectionLaws] in
lemma change_cut (ha : A.Good P Q a) (hq : F.mass < Q.width)
    (e : A.Compatible R x (P.cut F) (A.res Q F a).ker)
    (he : F.mass = X.mass) :
    A.Compatible R x (P.cut X) (A.res Q X a).ker := by
  have hp := hq.trans_le (ha.width_le h.mds ((MP.mass_nonneg _).trans_lt hq))
  exact e.arrow (ha.horizontal.res h.mds F) (ha.horizontal.res h.mds X) <|
    (h.res_arrowIso ha.horizontal ha.horizontal he hp hq (he ▸ hp) (he ▸ hq)).mpr <|
      h.mds.arrow_refl ha.horizontal

end Compatible

/-- Good arrows with compatible kernels at all common restrictions. -/
def Tag (A : Slots G ι S) (P Q : Chart G ι) (a : Cut S) (R T : Chart G ι) (b : Cut S) : Prop :=
  ∀ ⦃d : ℝ⦄ (F X : MP G ι), 0 < d → F.mass = Q.width - d → X.mass = T.width - d →
    A.Compatible (P.cut F) (A.res Q F a).ker (R.cut X) (A.res T X b).ker

namespace Tag

lemma symm (e : A.Tag P Q a R T b) : A.Tag R T b P Q a :=
  fun _ F X hd hf hx => (e X F hd hx hf).symm

lemma res (e : A.Tag P Q a R T b) (h : A.MDS) (X) :
    A.Tag P Q a (R.cut X) (T.cut X) (A.res T X b) := by
  intro d F Y hd hf hy
  rw [h.res_res,Chart.cut_cut]
  exact e F _ hd hf (by rw [MP.mass_add,hy,Chart.width_cut]; ring)

variable [Infinite ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h
variable {d : ℝ}

lemma of_compatible (ha : A.Good P Q a) (hb : A.Good R T b)
    (he : Q.width = T.width) (hk : A.Compatible P a.ker R b.ker) :
    A.Tag P Q a R T b := by
  intro d F X hd hf hx
  have hq : F.mass < Q.width := by linarith
  exact ((Compatible.res_iff h ha hb hq (he ▸ hq)).mpr hk).change_cut
    h hb (he ▸ hq) (by rw [hf,hx,he])

omit [Infinite ι] [A.DetectionLaws] [A.ArrowLaws] h in
lemma compatible (e : A.Tag P Q a R T b)
    (ha : A.Horizontal P Q a) (hb : A.Horizontal R T b)
    (he : Q.width = T.width) (hq : 0 < Q.width) :
    A.Compatible P a.ker R b.ker := by
  simpa only [Chart.cut_zero,ha.res_zero,hb.res_zero] using
    e 0 0 hq (by simp) (by simp [he])

lemma trans {P' Q' a'} (e : A.Tag P Q a R T b) (e' : A.Tag R T b P' Q' a')
    (ha : A.Good P Q a) (ha' : A.Good P' Q' a') (ht : 0 < T.width) :
    A.Tag P Q a P' Q' a' := by
  intro d F F' hd hf hf'
  obtain ⟨X,hx⟩ := MP.exists_mass G ι (sub_nonneg.mpr (min_le_left d T.width))
  obtain ⟨Y,hy⟩ := MP.exists_mass G ι (sub_nonneg.mpr (min_le_right d T.width))
  have hd' := lt_min hd ht
  refine (Compatible.res_iff h (F := X) (ha.res h.mds F) (ha'.res h.mds F')
    (by rw [hx,Chart.width_cut,hf]; linarith)
    (by rw [hx,Chart.width_cut,hf']; linarith)).mp ?_
  rw [h.mds.res_res,h.mds.res_res,Chart.cut_cut,Chart.cut_cut]
  exact (e _ Y hd' (by rw [MP.mass_add,hf,hx]; ring) hy).trans
    (e' Y _ hd' hy (by rw [MP.mass_add,hf',hx]; ring))

lemma unres {X} (e : A.Tag P Q a (R.cut X) (T.cut X) (A.res T X b))
    (ha : A.Good P Q a) (hb : A.Good R T b)
    (hq : 0 < Q.width) (ht : 0 < (T.cut X).width) : A.Tag P Q a R T b := by
  have hb' := hb.res h.mds X
  have ee := (e.symm.trans h e hb' hb' hq).compatible hb'.horizontal hb'.horizontal rfl ht
  have hx : X.mass < T.width := by rwa [Chart.width_cut,sub_pos] at ht
  have eb := of_compatible h hb hb rfl ((Compatible.res_iff h hb hb hx hx).mp ee)
  exact e.trans h (eb.res h.mds X).symm ha hb ht

lemma exists_good (ha : A.Good P Q a) (hq : 0 < Q.width)
    (hk : A.Compatible P a.ker P a.ker)
    (ht : 0 < T.width) (hw : R.width - T.width = P.width - Q.width) :
    ∃ b, A.Good R T b ∧ A.Tag P Q a R T b := by
  obtain ⟨F,hf⟩ := MP.exists_mass G ι (sub_nonneg.mpr (min_le_left Q.width T.width))
  obtain ⟨X,hx⟩ := MP.exists_mass G ι (sub_nonneg.mpr (min_le_right Q.width T.width))
  have hd := lt_min hq ht
  have hf' : F.mass < Q.width := by linarith
  have hx' : X.mass < T.width := by linarith
  have hr : X.mass < R.width := by linarith [ha.width_le h.mds hq]
  have ha' := ha.res h.mds F
  have he : (Q.cut F).width = (T.cut X).width := by rw [Chart.width_cut,Chart.width_cut]; linarith
  obtain ⟨b,hb,eb⟩ := h.extensible.translate hr hx'
    (by rw [Chart.width_cut,Chart.width_cut]; linarith) he ha'.horizontal
  have hb' := eb.good ha' (hb.res h.mds X)
  have hg := (h.mds.good_res_iff hb hx').mp hb'
  refine ⟨_,hg, unres h (X := X) ?_ ha hg hq (by rwa [Chart.width_cut,sub_pos])⟩
  have hk' := (Compatible.res_iff h ha ha hf' hf').mpr hk
  exact ((of_compatible h ha ha rfl hk).res h.mds F).trans h
    (of_compatible h ha' hb' he (hk'.arrow ha'.horizontal hb'.horizontal eb))
    ha hb' (by rwa [Chart.width_cut, sub_pos])

end Tag
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
