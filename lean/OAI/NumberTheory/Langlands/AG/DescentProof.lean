module

public import OAI.NumberTheory.Langlands.AG.DescentAPI
public import OAI.NumberTheory.Langlands.AG.AmpleProof
public import OAI.NumberTheory.Langlands.AG.GammaBase

/-!
# Proof of ample descent

Via quasi-affineness and section base change.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

variable {k : Type} [CommRing k] {X Y : Space k}

section

variable {A B : CommAlgCat.{0} k}
  {f : X ⟶ Spec A} {g : Y ⟶ Spec B} {φ : A ⟶ B} {i : Y ⟶ X}

lemma exists_nonvanishing_of_flat (sq : IsPullback i g f (Spec.map φ))
    (hφ : φ.hom.toRingHom.Flat) (P : ShortPresentation X)
    {M : QC X} (hm : M.IsBundle) {t : ((pull i).obj M).Sec}
    {p : Y.Pt} (hp : p ∈ t.nonvanishing) :
    ∃ s : M.Sec, ptMap i p ∈ s.nonvanishing := by
  obtain ⟨D⟩ := Param.Base.nonempty sq
  have := P.sec_small M
  have := (P.base D).sec_small ((pull i).obj M)
  obtain ⟨S⟩ := SecModel.nonempty f M
  obtain ⟨T⟩ := SecModel.nonempty g ((pull i).obj M)
  obtain ⟨z, rfl⟩ := T.sec.surjective t
  induction p using Pt.inductionField with
  | point K y =>
    rw [Sec.point_mem_nonvanishing_bot _ (hm.pull _), T.sec_eval] at hp
    rw [ptMap_point]
    by_contra! h
    apply hp
    refine (S.isBC_restrict T sq hφ P).inductionOn
      (motive := fun w => T.eval y w = 0) z ?_ ?_ ?_
    · intro m
      rw [S.eval_restrict, ← S.sec_eval]
      exact not_not.mp (mt ((S.sec m).point_mem_nonvanishing_bot hm _).mpr (h _))
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
    · intro s a ha
      rw [map_smulₛₗ, ha, smul_zero]

end

class DescentInputs (k : Type) [CommRing k] : Prop where
  short {X : Space k} {A : CommAlgCat.{0} k} (f : X ⟶ Spec A) (c : FlatCover A) :
    (∀ i, QcSepScheme (pb f (Spec.map (c.f i)))) → Nonempty (ShortPresentation X)

namespace Descent

variable {A : CommAlgCat.{0} k}

structure On (f : X ⟶ Spec A) (c : FlatCover A) (L : Line X) : Prop where
  hz : RelFpqc f
  ample (i : c.I) {Y : Space k} {a : Y ⟶ X} {g : Y ⟶ Spec (c.B i)} :
    IsPullback a g f (Spec.map (c.f i)) → Ample (L.pull a)

variable {f : X ⟶ Spec A} {c : FlatCover A} {L : Line X} [AmpleAPI]

lemma On.rel (h : On f c L) (i) :
    RelAmple (pb.snd f (Spec.map (c.f i))) (L.pull (pb.fst f (Spec.map (c.f i)))) := by
  have := (IsAffine.spec (c.B i)).qcSepScheme
  exact (h.ample i (pb.isPullback ..)).relAmple (QcSepScheme.sep _)

lemma On.qc (h : On f c L) : QuasiCompact f :=
  FpqcLocal.of_joint _ h.hz c.joint (fun i => (h.rel i).quasiCompact)

lemma On.compact (h : On f c L) : CompactSpace X.Pt :=
  (h.qc.isQuasiCompact (IsAffine.spec _).isQuasiCompact).compact

lemma On.qsep (h : On f c L) : QuasiSeparated f :=
  FpqcLocal.of_joint _ h.hz c.joint (fun i => (h.rel i).separated.quasiSeparated)

lemma On.pow (h : On f c L) {n : ℤ} (hn : 0 < n) : On f c (L.pow n) where
  hz := h.hz
  ample i _ _ _ sq := by rw [Line.pull_pow, Ample.pow_iff hn]; exact h.ample i sq

lemma On.pull (h : On f c L) {j : Y ⟶ X} (hj : Affine j) : On (j ≫ f) c (L.pull j) where
  hz := hj.representable.relFpqc.comp h.hz
  ample i {U a g} sq := by
    let t := pb.isPullback f (Spec.map (c.f i))
    let s := sq.of_bot' t
    change Ample (L.pull (a ≫ j))
    rw [s.w]
    exact (h.ample i t).pull_affine (hj.base s)

lemma On.of_iso (h : On f c L) {M : Line X} (e : L.sheaf ≅ M.sheaf) : On f c M where
  hz := h.hz
  ample i _ a _ sq := (h.ample i sq).of_iso ((QC.pull a).mapIso e)

variable [DescentInputs k]

lemma On.short (h : On f c L) : Nonempty (ShortPresentation X) :=
  DescentInputs.short f c fun i => (h.ample i (pb.isPullback ..)).qcSepScheme

lemma On.exists_nonvanishing (h : On f c L) (p : X.Pt) :
    ∃ (n : ℤ) (s : (L.pow n).sheaf.Sec), 0 < n ∧ p ∈ s.nonvanishing := by
  obtain ⟨P⟩ := h.short
  obtain ⟨i, q, rfl⟩ := (c.joint.base (fun _ => (pb.isPullback f _).flip)).pt p
  let sq := pb.isPullback f (Spec.map (c.f i))
  obtain ⟨n, t, hn, ht, _⟩ := (h.ample i sq).cover q
  have hex : ∃ u : ((L.pow n).pull (pb.fst _ _)).sheaf.Sec, q ∈ u.nonvanishing := by
    rw [Line.pull_pow]
    exact ⟨t, ht⟩
  obtain ⟨u, hu⟩ := hex
  obtain ⟨s, hs⟩ := exists_nonvanishing_of_flat sq (c.flat i) P (L.pow n).isLine.isBundle hu
  exact ⟨n, s, hn, hs⟩

variable [ProjFacts k] [TargetLocal (k := k) Affine]

lemma On.qa (h : On f c (Line.one X)) : IsQuasiAffine X := by
  obtain ⟨P⟩ := h.short
  have := h.hz.dom
  have := P.sec_small (unit X)
  let g := Spec.map (Space.gammaLift f)
  suffices hi : OpenImm X.toGamma from
    (IsAffine.spec _).isQuasiAffine.ample_one.pull_open hi h.compact
  refine FpqcLocal.of_joint _ (relFpqc _)
    (c.joint.base (fun _ => (pb.isPullback g _).flip)) fun i => ?_
  let t := pb.isPullback g (Spec.map (c.f i))
  let s := pb.isPullback X.toGamma (pb.fst g (Spec.map (c.f i)))
  refine (X.isAffinization_toGamma.flat s t (c.flat i) P).openImm ?_
  have e : X.toGamma ≫ g = f := Space.gammaLift_fac f
  exact h.ample i (e ▸ s.paste_vert t)

lemma On.qa_away (h : On f c L) (s : L.sheaf.Sec) : IsQuasiAffine s.away.space := by
  let j := s.away.ι
  have hu : (s.pull j).nonvanishing = Set.univ := by
    rw [Sec.nonvanishing_pull _ L.isLine.isBundle, Set.preimage_eq_univ_iff]
    exact (range_ptMap_onSet _).subset
  have : IsIso (s.pull j).hom := Sec.isIso_hom_of_univ (L := L.pull j) _ hu
  exact ((h.pull (Sec.affineAway s)).of_iso (M := Line.one _) (asIso (s.pull j).hom).symm).qa

lemma On.cover (h : On f c L) (p : X.Pt) :
    ∃ (Y : Space k) (j : Y ⟶ X), OpenImm j ∧ p ∈ Set.range (ptMap j) ∧
      L.cls.PCut (Set.range (ptMap j)) ∧ (0 : Pic Y).IsAmple := by
  obtain ⟨n, s, hn, hs⟩ := h.exists_nonvanishing p
  refine ⟨_, _, Sec.awayOpenImm s, (range_ptMap_onSet _).ge hs, ⟨n, hn, ?_⟩, ?_⟩
  · rw [← Line.cls_pow, Pic.cut_cls]
    exact ⟨s, (range_ptMap_onSet _).symm⟩
  · rw [← Line.cls_one, Pic.isAmple_cls]
    exact (h.pow hn).qa_away s

lemma On.descend (h : On f c L) : Ample L := by
  have := h.hz.dom
  have := h.compact
  choose Y j ho hp hc ha using h.cover
  have : IsScheme X := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
      (fun p => (ho p).isOpen) (fun p _ => Set.mem_iUnion.mpr ⟨p, hp p⟩)
    refine .of_cover (fun p : t => ho p) (fun p => ?_) (fun p => (ha p).scheme)
    obtain ⟨q, hq, hq'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
    exact ⟨⟨q, hq⟩, hq'⟩
  have := (IsAffine.spec A).qcSepScheme
  have hq : QuasiSeparated X.toPt := h.qsep.comp (QcSepScheme.sep _).quasiSeparated
  exact Pic.isAmple_cls.mp (Pic.ClearsCuts.of_cover (SectionExtension.clearsCuts hq.sectionExtension)
    (fun p => ⟨_, _, ho p, hp p, hc p, (ha p).positive⟩))

end Descent

theorem proveAmpleDescent [AmpleAPI]
    [∀ k : Type, ∀ [CommRing k], DescentInputs k]
    [∀ k : Type, ∀ [CommRing k], ProjFacts k]
    [∀ k : Type, ∀ [CommRing k], TargetLocal (k := k) Affine] :
    AmpleDescent where
  of_fLocal {k _ X Y f L} hz h := by
    rintro U V a g b sq ⟨A, ⟨e⟩⟩
    have t : IsPullback (𝟙 U) (g ≫ e.inv) g e.hom :=
      .of_horiz_isIso ⟨by rw [Category.assoc, e.inv_hom_id, Category.id_comp, Category.comp_id]⟩
    have sq' : IsPullback a (g ≫ e.inv) f (e.hom ≫ b) := t.paste_horiz sq
    let y := (e.hom ≫ b).app (𝟙 A)
    obtain ⟨c, hc⟩ := h y
    refine Descent.On.descend (c := c) ⟨hz.base sq', ?_⟩
    intro i W j r s
    have hi := hc i (𝟙 _)
    rw [Category.comp_id, ofPoint_map, show ofPoint y = _ from ofPoint_app_id _] at hi
    exact (RelAmple.factor (pb.isPullback ..) hi (s.paste_horiz sq') _ (Category.id_comp _)).ample
      (.spec _)

end OAI.NumberTheory.Langlands.AG
