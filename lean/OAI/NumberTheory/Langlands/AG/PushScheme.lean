module

public import OAI.NumberTheory.Langlands.AG.QC.PushBase
public import OAI.NumberTheory.Langlands.AG.Separated

/-! # Pushforward on schemes -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}


lemma shortCover_of_qc [IsScheme X] (hc : IsQuasiCompact X) :
    Nonempty (ShortCover X) := by
  have := hc.compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ Chart.isOpen_range
    (fun (p : X.Pt) _ => Set.mem_iUnion.mpr (Chart.cover p))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥s
  let c : Fin n → Chart X := fun i => (e.symm i).1
  have joint : ZarJoint (fun i => (c i).ι) := by
    refine .of_open (fun _ => Chart.openImm _) fun p => ?_
    obtain ⟨a, ha, hp⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
    obtain ⟨i, hi⟩ := e.symm.surjective ⟨a, ha⟩
    have : c i = a := congrArg Subtype.val hi
    exact ⟨i, by rw [Chart.range_ptMap, this]; exact hp⟩
  exact ⟨{ I := Fin n, x := fun i => ⟨_, (c i).x⟩, joint := joint.fpqc }⟩

lemma shortPresentation_of_qcqs [IsScheme X] (hc : IsQuasiCompact X)
    (hs : QuasiSeparated (toPt X)) :
    Nonempty (ShortPresentation X) := by
  obtain ⟨C⟩ := shortCover_of_qc hc
  have h (i j) : Nonempty (ShortCover (pb (ofPoint (C.x i).pt) (ofPoint (C.x j).pt))) :=
    shortCover_of_qc
      (((QuasiCompact.of_comp (quasiCompact _) hs).pb_snd _).isQuasiCompact
        (IsAffine.spec _).isQuasiCompact)
  exact ⟨.ofCover C (fun i j => (h i j).some)⟩

lemma shortOver_of_qcqs {f : X ⟶ Y}
    (hr : Representable f) (hc : QuasiCompact f) (hs : QuasiSeparated f) :
    ShortOver f := by
  intro A y
  have : IsScheme (pb f (ofPoint y)) := hr.test _
  exact shortPresentation_of_qcqs (hc.test _) ((hs.pb_snd _).comp
    ((separated (toPt (Spec A))).quasiSeparated))

lemma shortOver [QcSepScheme X] [QcSepScheme Y] (f : X ⟶ Y) : ShortOver f :=
  shortOver_of_qcqs (representable f) (quasiCompact f) (separated f).quasiSeparated

lemma Affine.shortOver {f : X ⟶ Y} (h : Affine f) : ShortOver f :=
  shortOver_of_qcqs h.representable h.quasiCompact h.separated.quasiSeparated

namespace QC
variable {f : X ⟶ Y}

lemma hasPush_of_qcqs [IsScheme X] [IsScheme Y]
    (hc : QuasiCompact f) (hs : QuasiSeparated f) : HasPush f :=
  hasPush_of_short (shortOver_of_qcqs (representable f) hc hs)

instance [QcSepScheme X] [QcSepScheme Y] : HasPush f :=
  hasPush_of_short (shortOver f)

end QC

lemma Space.pb.isIso_lift {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) :
    IsIso (Space.pb.lift a b sq.w) := by
  have : IsPullback (Space.pb.lift a b sq.w) b (Space.pb.snd f g) (𝟙 Y) :=
    IsPullback.of_right (by rw [Category.id_comp]; exact sq) rfl (pb.isPullback ..)
  exact this.isIso_fst_of_isIso

namespace QC

open Langlands

open Function
variable {f : X ⟶ Y} {M : QC X} {N : QC Y}
variable {A B : CommAlgCat.{0} k} {y : Y A} {i : W ⟶ X} {b : W ⟶ Spec A}

@[expose] def pushSectionsSq (g : (pull f).obj N ⟶ M)
    (sq : IsPullback i b f (ofPoint y)) (v : N.obj y) : ((pull i).obj M).Sec :=
  (pushSections g y v).pull (pb.lift i b sq.w)

lemma pushSectionsSq_eval (g : (pull f).obj N ⟶ M)
    (sq : IsPullback i b f (ofPoint y)) (v : N.obj y) (w : W B) :
    (pushSectionsSq g sq v).eval w =
      g.app (i.app w) (N.map (b.app w) (sq.w_app w).symm v) := rfl

lemma isPushAt_iff_sq (g : (pull f).obj N ⟶ M) (sq : IsPullback i b f (ofPoint y)) :
    IsPushAt g y ↔ Bijective (pushSectionsSq g sq) := by
  have := Space.pb.isIso_lift sq
  exact ((sec_pull_isIso (pb.lift i b sq.w)).of_comp_iff' (pushSections g y)).symm

variable {g : (pull f).obj N ⟶ M}

@[expose] def IsPushAt.modelSq (h : IsPushAt g y) (sq : IsPullback i b f (ofPoint y)) :
    SecModel b ((pull i).obj M) where
  P := N.obj y
  sec := {
    Equiv.ofBijective _ ((isPushAt_iff_sq g sq).mp h) with
    map_add' := fun v w => congrArg (fun s => s.pull (pb.lift i b sq.w))
      (pushSections_add g v w)
  }
  smul a v _ w := congrArg (fun s => s.eval ((pb.lift i b sq.w).app w))
    (pushSections_smul g a v)

lemma IsPushAt.modelSq_eval (h : IsPushAt g y) (sq : IsPullback i b f (ofPoint y))
    (w : W B) (v : N.obj y) :
    (h.modelSq sq).eval w v = g.app (i.app w) (N.map (b.app w) (sq.w_app w).symm v) := rfl

lemma isPushAt_iff_spec {i : Spec B ⟶ X} {φ : A ⟶ B}
    (sq : IsPullback i (Spec.map φ) f (ofPoint y)) :
    IsPushAt g y ↔ Bijective (fun v =>
      g.app (i.app (𝟙 B)) (N.map φ (sq.w_app (𝟙 B)).symm v)) := by
  have h : Bijective (fun s : ((pull i).obj M).Sec => s.eval (𝟙 B)) :=
    ⟨fun _ _ e => spec_sec_ext e, fun v => ⟨specSec v, specMap_id _⟩⟩
  exact (isPushAt_iff_sq g sq).trans (h.of_comp_iff' _).symm

end QC
end OAI.NumberTheory.Langlands.AG
