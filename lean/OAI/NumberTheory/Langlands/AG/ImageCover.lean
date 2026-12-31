module

public import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-!
# Checking over opens covering the image

Also basic lemmas about empty spaces, squares of opens and locality around a closed image.
-/

public section

open OAI.NumberTheory.Langlands

open _root_.CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.TargetLocal

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

variable (P : MorProp k) [TargetLocal P] [BaseStable P]

lemma of_open_at (hz : RelZariski f) (h : ∀ p : Y.Pt, ∃ (U : Space k) (j : U ⟶ Y),
    OpenImm j ∧ p ∈ Set.range (ptMap j) ∧ P (pb.snd f j)) : P f := by
  choose U j hj hmem hp using h
  exact of_joint P hz (ZarJoint.of_open hj fun p => ⟨p, hmem p⟩) hp

lemma factor_image (hz : RelZariski f)
    (h : ∀ p : X.Pt, ∃ (U : Space k) (j : U ⟶ Y),
      OpenImm j ∧ ptMap f p ∈ Set.range (ptMap j) ∧ P (pb.snd f j)) :
    ∃ (U : Space k) (a : X ⟶ U) (i : U ⟶ Y), OpenImm i ∧ a ≫ i = f ∧ P a := by
  choose V j hj hmem hp using h
  let S := ⋃ p, Set.range (ptMap (j p))
  have hS : IsOpen S := isOpen_iUnion fun p => (hj p).isOpen
  let i := (Y.onSet S).ι
  have hi : OpenImm i := openImm_onSet hS
  have hr : Set.range (ptMap i) = S := range_ptMap_onSet _
  have hfi : Set.range (ptMap f) ⊆ Set.range (ptMap i) := by
    rw [hr]
    rintro _ ⟨p, rfl⟩
    exact Set.mem_iUnion.mpr ⟨p, hmem p⟩
  let a := hi.lift f hfi
  have ha : a ≫ i = f := hi.lift_fac f hfi
  have sq : IsPullback (𝟙 X) a f i := .of_horiz_isIso_mono ⟨by rw [ha, Category.id_comp]⟩
  refine ⟨_, a, i, hi, ha, of_open_at P (hz.base sq) fun q => ?_⟩
  have : ptMap i q ∈ S := hr.le ⟨q, rfl⟩
  obtain ⟨p, hq⟩ := Set.mem_iUnion.mp this
  refine ⟨_, pb.fst i (j p), (hj p).pb_fst _, ?_, ?_⟩
  · rw [(pb.isPullback _ _).range_ptMap]
    exact hq
  · exact BaseStable.factor P (pb.isPullback _ _) (hp p)
      ((pb.isPullback _ _).paste_horiz sq) (pb.snd i (j p)) (pb.isPullback _ _).w.symm

end OAI.NumberTheory.Langlands.AG.TargetLocal

/-! ## Pullback squares of opens
-/

open _root_.CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.OpenImm

open Space

variable {k : Type} [CommRing k] {X Y U V : Space k}
  {f : X ⟶ Y} {g : U ⟶ V} {i : U ⟶ X} {j : V ⟶ Y}

lemma isPullback_of_range (hi : OpenImm i) [Mono j] (h : i ≫ f = g ≫ j)
    (hr : ptMap f ⁻¹' Set.range (ptMap j) ⊆ Set.range (ptMap i)) :
    IsPullback i g f j := by
  have := hi.mono
  refine .mk' h (fun _ _ _ e _ => (cancel_mono i).mp e) ?_
  intro T a b hab
  have hsub : Set.range (ptMap a) ⊆ Set.range (ptMap i) := by
    rintro _ ⟨p, rfl⟩
    exact hr ⟨ptMap b p, by rw [← ptMap_comp, ← hab, ptMap_comp]⟩
  obtain ⟨l, hl⟩ := hi.exists_lift _ hsub
  exact ⟨l, hl, (cancel_mono j).mp (by rw [Category.assoc, ← h, ← Category.assoc, hl, hab])⟩

lemma exists_isPullback (hi : OpenImm i) (hj : OpenImm j)
    (hr : Set.range (ptMap i) = ptMap f ⁻¹' Set.range (ptMap j)) :
    ∃ g, IsPullback i g f j := by
  have := hj.mono
  have hsub : Set.range (ptMap (i ≫ f)) ⊆ Set.range (ptMap j) := by
    rw [ptMap_comp', Set.range_comp, hr]
    exact Set.image_preimage_subset _ _
  obtain ⟨g, hg⟩ := hj.exists_lift _ hsub
  exact ⟨g, hi.isPullback_of_range hg.symm hr.ge⟩

end OAI.NumberTheory.Langlands.AG.OpenImm

/-! ## Spaces with empty point set
-/

open _root_.CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

lemma Space.spec_empty_iff {A : CommAlgCat.{0} k} :
    IsEmpty (Spec A).Pt ↔ Subsingleton A := by
  constructor
  · intro h
    cases subsingleton_or_nontrivial A with
    | inl h => exact h
    | inr h => exact isEmptyElim ((ptSpec A).symm (Classical.ofNonempty : PrimeSpectrum A))
  · intro h
    exact ⟨fun p => isEmptyElim (ptSpec A p)⟩

lemma Space.nonempty_hom_of_empty (h : IsEmpty X.Pt) (Y : Space k) [Zariski Y] :
    Nonempty (X ⟶ Y) := by
  obtain ⟨f, _⟩ := Zariski.exists_hom (fun {_} (_ : X.obj _) (_ : Y.obj _) => False)
    (by simp) (by simp) (fun x p => isEmptyElim (point x p))
  exact ⟨f⟩

lemma Space.hom_eq_of_empty [ZariskiSep Y] (h : IsEmpty X.Pt) (f g : X ⟶ Y) : f = g :=
  hom_ext fun _ x => ZariskiSep.eq_of_locEq fun p => isEmptyElim (point x p)

lemma Space.nonempty_iso_of_empty [Zariski X] [Zariski Y]
    (hx : IsEmpty X.Pt) (hy : IsEmpty Y.Pt) : Nonempty (X ≅ Y) :=
  ⟨⟨(nonempty_hom_of_empty hx Y).some, (nonempty_hom_of_empty hy X).some,
    hom_eq_of_empty hx _ _, hom_eq_of_empty hy _ _⟩⟩

lemma IsAffine.of_empty [Zariski X] (h : IsEmpty X.Pt) : IsAffine X := by
  let A := CommAlgCat.of k Unit
  have : Subsingleton A := inferInstanceAs (Subsingleton Unit)
  exact ⟨A, nonempty_iso_of_empty (spec_empty_iff.mpr this) h⟩

lemma ClosedImm.of_empty (hz : RelZariski f) (h : IsEmpty X.Pt) : ClosedImm f where
  affine := by
    intro A T i g j sq
    have : Zariski T := hz sq
    exact .of_empty ⟨fun p => isEmptyElim (ptMap i p)⟩
  ring := by
    intro A B φ i j _
    have : Subsingleton B := spec_empty_iff.mp ⟨fun p => isEmptyElim (ptMap i p)⟩
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

end OAI.NumberTheory.Langlands.AG

/-! ## Locality around a closed image
-/

open _root_.CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.TargetLocal

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

lemma of_image_closed (P : MorProp k) [TargetLocal P] [BaseStable P]
    (hc : ∀ {U V : Space k} {j : U ⟶ V}, ClosedImm j → P j)
    (hz : RelZariski f) (hr : IsClosed (Set.range (ptMap f)))
    (h : ∀ p : X.Pt, ∃ (U : Space k) (j : U ⟶ Y),
      OpenImm j ∧ ptMap f p ∈ Set.range (ptMap j) ∧ P (pb.snd f j)) : P f := by
  refine of_open_at P hz fun q => ?_
  by_cases hq : q ∈ Set.range (ptMap f)
  · obtain ⟨p, rfl⟩ := hq
    exact h p
  · let S := (Set.range (ptMap f))ᶜ
    let i := (Y.onSet S).ι
    have hi : Set.range (ptMap i) = S := range_ptMap_onSet _
    refine ⟨_, i, openImm_onSet hr.isOpen_compl, hi.ge hq,
      hc (.of_empty (hz.base (pb.isPullback _ _)) ⟨fun p => ?_⟩)⟩
    apply hi.le (Set.mem_range_self (ptMap (pb.snd f i) p))
    exact ⟨_, (pb.isPullback _ _).pt_comm p⟩

end OAI.NumberTheory.Langlands.AG.TargetLocal
