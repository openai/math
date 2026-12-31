module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.LargeEpic

/-!
# Horizontal factors and change of width
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S} {P Q R T : Chart G ι} {a b : Cut S}

section
variable [A.DetectionLaws] (w : A.Seams)

include w

/-- Any post-factor of horizontal maps by a good map is horizontal. -/
lemma Good.horizontal_of_seq (ha : A.Good P Q a)
    (hb : b.Hom (A.obj Q) (A.obj R)) (hc : A.Horizontal P R (a ≫ₖ b)) :
    A.Horizontal Q R b := by
  refine (w.detects ha.infinite).horizontal hb ?_
  rintro _ ⟨i,hi,f,rfl⟩
  rw [← (show A.OntoAt P Q a i from hi) f, ← Cut.image_seq]
  exact hc.slot_le _

lemma Good.factor (ha : A.Good P Q a) (hb : A.Horizontal P R b)
    (hk : a.ker ≤ b.ker) :
    A.Horizontal Q R (a.rev ≫ₖ b) :=
  Good.horizontal_of_seq w ha ((ha.epic w.mds).factor_hom hb.hom hk) (by
    rwa [(ha.epic w.mds).seq_factor hb.hom.rel hk])

lemma Good.ker_le (ha : A.Good P Q a) (hb : A.Horizontal P R b) :
    a.ker ≤ b.ker ↔ ∃ c, A.Horizontal Q R c ∧ a ≫ₖ c = b := by
  refine ⟨fun hk => ⟨_,ha.factor w hb hk, (ha.epic w.mds).seq_factor hb.hom.rel hk⟩, ?_⟩
  rintro ⟨c,-,rfl⟩
  exact Cut.ker_le_seq ..

lemma Good.hiso_factor (ha : A.Good P Q a) (hb : A.Good P R b)
    (hk : a.ker = b.ker) :
    A.HIso Q R (a.rev ≫ₖ b) :=
  ⟨ha.factor w hb.horizontal hk.le, by
    rw [Cut.rev_seq,Cut.rev_rev]
    exact hb.factor w ha.horizontal hk.ge⟩

lemma Good.arrowIso (ha : A.Good P Q a) (hb : A.Good R T b)
    {u} (hu : A.HIso P R u) (hu' : u.image a.ker = b.ker) :
    A.ArrowIso P Q a R T b := by
  have e : a.ker = (u ≫ₖ b).ker := by
    rw [Cut.ker_seq,← hu',hu.iso.rev_image_image ha.hom.rel.has_ker]
  exact ⟨_,_,hu,ha.hiso_factor w (hu.seq_good hb) e,
    (ha.epic w.mds).seq_factor (hu.hom.seq hb.hom).rel e.le⟩

end

namespace ArrowIso

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma ontoAt (e : A.ArrowIso P Q a R T b) (i) :
    A.OntoAt P Q a i → A.OntoAt R T b i := by
  obtain ⟨u,v,hu,hv,e⟩ := e
  intro h f
  rw [← hu.slot, ← Cut.image_seq,← e,Cut.image_seq,h f,hv.slot]

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma ker_image {u v} (hu : A.HIso P R u) (hv : A.HIso Q T v)
    (e : a ≫ₖ v = u ≫ₖ b) (ha : A.Horizontal P Q a) (hb : A.Horizontal R T b) :
    u.image a.ker = b.ker := by
  have ea : (a ≫ₖ v).ker = a.ker := by
    rw [Cut.ker_seq,hv.iso.ker,ha.hom.rel.rev.image_lo,Cut.mulVal_rev]
  rw [← ea,e,hu.iso.epic.ker_seq_image hb.hom.rel]

end ArrowIso

section
variable [A.ArrowLaws]

lemma Good.seq [Uncountable ι] (h : A.Scene) (ha : A.Good P Q a) (hb : A.Good Q R b) :
    A.Good P R (a ≫ₖ b) :=
  ⟨ha.horizontal.seq hb.horizontal, infinite_of_countable_compl <|
    ((ha.countable h).union (hb.countable h)).mono (fun _ hi => by
      by_contra hc
      obtain ⟨hi₁,hi₂⟩ := not_or.mp hc
      exact hi (OntoAt.seq (not_not.mp hi₁) (not_not.mp hi₂)))⟩

variable [A.DetectionLaws]

lemma Scene.extensible (h : A.Scene) : A.Extensible where
  mds := h.mds
  exists_iso := h.exists_iso
  lift hp hq ha := (h.res_bij _ _ _ hp hq).surjOn ha

lemma Horizontal.good_iff_largeEpic [Uncountable ι] (h : A.Scene)
    (ha : A.Horizontal P Q a) (hp : 0 < P.width) (hq : 0 < Q.width) :
    A.Good P Q a ↔ A.LargeEpic P Q a :=
  ⟨fun hg => h.extensible.largeEpic hg hp hq, ha.good_of_largeEpic h.mds⟩

lemma Good.res_ker_le [Infinite ι] (h : A.Scene)
    (ha : A.Good P Q a) (hb : A.Horizontal P R b)
    {F : MP G ι} (hq : F.mass < Q.width) (hr : F.mass < R.width) :

    (A.res Q F a).ker ≤ (A.res R F b).ker ↔ a.ker ≤ b.ker := by
  rw [ha.ker_le h.toSeams hb,(ha.res h.mds _).ker_le h.toSeams (hb.res h.mds F)]
  constructor
  · rintro ⟨c,hc',e⟩
    obtain ⟨c,hc,rfl⟩ := h.extensible.lift hq hr hc'
    rw [← h.mds.res_seq hc] at e
    exact ⟨_,hc,h.mds.res_inj (ha.horizontal.seq hc) hb hr e⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,hc.res h.mds F,(h.mds.res_seq hc F).symm⟩

lemma Good.res_ker_eq [Infinite ι] (h : A.Scene)
    (ha : A.Good P Q a) (hb : A.Good P R b)
    {F : MP G ι} (hq : F.mass < Q.width) (hr : F.mass < R.width) :
    (A.res Q F a).ker = (A.res R F b).ker ↔ a.ker = b.ker := by
  rw [le_antisymm_iff,ha.res_ker_le h hb.horizontal hq hr, hb.res_ker_le h ha.horizontal hr hq,
    ← le_antisymm_iff]

end

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
