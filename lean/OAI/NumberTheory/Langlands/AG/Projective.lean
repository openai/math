module

public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Properties of (quasi-)projective maps
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {W X Y Z : Space k} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace ProjMap

lemma base (h : ProjMap f) {i : W ⟶ X} {a : W ⟶ Z} {j : Z ⟶ Y}
    (s : IsPullback i a f j) : ProjMap a :=
  let ⟨_, ha⟩ := h.exists_relAmple
  ⟨h.proper.base s, _, ha.base s⟩

lemma pb_snd (h : ProjMap f) (j : Z ⟶ Y) : ProjMap (pb.snd f j) :=
  h.base (pb.isPullback ..)

lemma pb_fst (h : ProjMap f) (j : Z ⟶ Y) : ProjMap (pb.fst j f) :=
  h.base (pb.isPullback ..).flip

lemma comp [AmpleAPI] [IsScheme Z] [CompactSpace Z.Pt]
    (hf : ProjMap f) (hg : ProjMap g) : ProjMap (f ≫ g) :=
  let ⟨_, ha⟩ := hf.exists_relAmple
  let ⟨_, hb⟩ := hg.exists_relAmple
  let ⟨_, hc⟩ := (ha.eventually_comp hb).exists
  ⟨hf.proper.comp hg.proper, _, hc⟩

end ProjMap

namespace QuasiProjMap

lemma base (h : QuasiProjMap f) {i : W ⟶ X} {a : W ⟶ Z} {j : Z ⟶ Y}
    (s : IsPullback i a f j) : QuasiProjMap a :=
  let ⟨_, ha⟩ := h.exists_relAmple
  ⟨h.finiteType.base s, _, ha.base s⟩

lemma pb_snd (h : QuasiProjMap f) (j : Z ⟶ Y) : QuasiProjMap (pb.snd f j) :=
  h.base (pb.isPullback ..)

lemma pb_fst (h : QuasiProjMap f) (j : Z ⟶ Y) : QuasiProjMap (pb.fst j f) :=
  h.base (pb.isPullback ..).flip

lemma comp [AmpleAPI] [IsScheme Z] [CompactSpace Z.Pt]
    (hf : QuasiProjMap f) (hg : QuasiProjMap g) : QuasiProjMap (f ≫ g) :=
  let ⟨_, ha⟩ := hf.exists_relAmple
  let ⟨_, hb⟩ := hg.exists_relAmple
  let ⟨_, hc⟩ := (ha.eventually_comp hb).exists
  ⟨hf.finiteType.comp hg.finiteType, _, hc⟩

end QuasiProjMap

variable [AmpleAPI]

lemma ProjMap.of_comp (h : ProjMap (f ≫ g)) (hg : Separated g) : ProjMap f :=
  let ⟨_, ha⟩ := h.exists_relAmple
  ⟨h.proper.of_comp hg, _, ha.of_comp hg⟩

lemma QuasiProjMap.of_comp (h : QuasiProjMap (f ≫ g)) (hg : Separated g) : QuasiProjMap f :=
  let ⟨_, ha⟩ := h.exists_relAmple
  ⟨Diag.cancel FiniteType h.finiteType hg.diagonal.finiteMap.finiteType, _, ha.of_comp hg⟩

lemma FiniteMap.projMap (h : FiniteMap f) : ProjMap f :=
  ⟨h.proper, _, h.affine.quasiAffine.relAmple (.one _)⟩

lemma ClosedImm.projMap (h : ClosedImm f) : ProjMap f :=
  h.finiteMap.projMap

lemma ProjMap.of_isIso (f : X ⟶ Y) [IsIso f] : ProjMap f :=
  (ClosedImm.of_isIso f).projMap

lemma Immersion.quasiProjMap (hi : Immersion f) (hq : QuasiCompact f) :
    QuasiProjMap f := by
  refine ⟨⟨?_, hq⟩, _, hi.quasiAffine hq⟩
  obtain ⟨_, i, j, hc, ho, rfl⟩ := hi
  exact hc.finiteMap.finiteType.locallyFiniteType.comp (ho.locally _)

lemma QuasiProjMap.projMap (h : QuasiProjMap f) (hc : UniversallyClosed f) : ProjMap f :=
  ⟨⟨h.finiteType, h.separated, hc⟩, h.exists_relAmple⟩

lemma QuasiProjMap.qp_of_target (h : QuasiProjMap f) [QP Y] : QP X :=
  (h.comp QP.quasiProjMap).qp

lemma quasiProjMap_of_qp [QP X] (f : X ⟶ Y) (hy : Separated Y.toPt) :
    QuasiProjMap f :=
  QuasiProjMap.of_comp QP.quasiProjMap hy

lemma QP.pullback [QP X] [QP Y] {a : W ⟶ X} {b : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (s : IsPullback a b i j) (hz : Separated Z.toPt) : QP W :=
  ((quasiProjMap_of_qp i hz).base s).qp_of_target

lemma QP.of_iso (e : X ≅ Y) [QP Y] : QP X :=
  (ProjMap.of_isIso e.hom).quasiProjMap.qp_of_target

end OAI.NumberTheory.Langlands.AG
