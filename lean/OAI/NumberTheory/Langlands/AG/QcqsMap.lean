module

public import OAI.NumberTheory.Langlands.AG.QcqsScheme.Qcqs
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Finite

/-! # A bundle of relative qcqs scheme properties -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- Relatively a qcqs scheme. -/
structure QcqsMap (f : X ⟶ Y) : Prop where
  rep : Representable f
  qc : QuasiCompact f
  qs : QuasiSeparated f

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Affine.qcqsMap (h : Affine f) : QcqsMap f :=
  ⟨h.representable, h.quasiCompact, h.separated.quasiSeparated⟩

namespace QcqsMap

lemma comp (hf : QcqsMap f) (hg : QcqsMap g) : QcqsMap (f ≫ g) :=
  ⟨hf.rep.comp hg.rep, hf.qc.comp hg.qc, hf.qs.comp hg.qs⟩

lemma of_comp (h : QcqsMap (f ≫ g)) (hg : QcqsMap g) : QcqsMap f :=
  ⟨h.rep.of_comp hg.rep, h.qc.of_comp hg.qs, h.qs.of_comp⟩

lemma base {W} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (h : QcqsMap f) (sq : IsPullback a b f g) : QcqsMap b :=
  ⟨h.rep.base sq, h.qc.base sq, h.qs.base sq⟩

lemma pb_fst (h : QcqsMap f) (g : Z ⟶ Y) : QcqsMap (pb.fst g f) :=
  h.base (pb.isPullback ..).flip

lemma pb_snd (h : QcqsMap f) (g : Z ⟶ Y) : QcqsMap (pb.snd f g) :=
  h.base (pb.isPullback ..)

instance : CompStable (k := k) QcqsMap :=
  ⟨fun X => (show Affine (𝟙 X) from CompStable.id _).qcqsMap, comp⟩

instance : BaseStable (k := k) QcqsMap := ⟨base⟩

lemma scheme [QcqsScheme Y] (h : QcqsMap f) : QcqsScheme X where
  toIsScheme := h.rep.scheme
  compact := (h.qc.isQuasiCompact (isQuasiCompact Y)).compact
  quasiSeparated := h.qs.comp QcqsScheme.quasiSeparated

end QcqsMap

instance (priority := low) [QcSepScheme X] : QcqsScheme X where
  compact := inferInstance
  quasiSeparated := (QcSepScheme.sep _).quasiSeparated

lemma QcqsScheme.toPtMap (X : Space k) [QcqsScheme X] : QcqsMap (toPt X) :=
  ⟨representable _, (quasiCompact_toPt X).mpr (isQuasiCompact X), QcqsScheme.quasiSeparated⟩

lemma qcqsMap [QcqsScheme X] [QcqsScheme Y] (f : X ⟶ Y) : QcqsMap f :=
  QcqsMap.of_comp (QcqsScheme.toPtMap X) (QcqsScheme.toPtMap Y)

instance (f : X ⟶ Z) (g : Y ⟶ Z) [QcqsScheme X] [QcqsScheme Y] [QcqsScheme Z] :
    QcqsScheme (pb f g) :=
  ((qcqsMap f).pb_snd g).scheme

lemma IsAffine.qcqs (h : IsAffine X) : QcqsScheme X :=
  have := h.qcSepScheme
  inferInstance

lemma OpenImm.qcqs [QcqsScheme Y] (h : OpenImm f)
    (hc : IsCompact (Set.range (ptMap f))) : QcqsScheme X where
  toIsScheme := h.scheme
  compact := ⟨by rwa [h.pt.isEmbedding.isCompact_iff, Set.image_univ]⟩
  quasiSeparated := h.separated.quasiSeparated.comp QcqsScheme.quasiSeparated

lemma qcqs_onSet [QcqsScheme X] {U : Set X.Pt} (ho : IsOpen U) (hc : IsCompact U) :
    QcqsScheme (X.onSet U).space :=
  (openImm_onSet ho).qcqs (by rwa [range_ptMap_onSet])

lemma Proper.qcqsMap (h : Proper f) : QcqsMap f :=
  ⟨h.finiteType.locallyFiniteType.representable, h.finiteType.quasiCompact, h.separated.quasiSeparated⟩

lemma FinitePresentation.qcqsMap (h : FinitePresentation f) : QcqsMap f :=
  ⟨h.locallyFinitePresentation.representable, h.quasiCompact, h.quasiSeparated⟩

end OAI.NumberTheory.Langlands.AG
