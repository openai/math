import OAI.CategoryTheory.DG.CoversOfContexts
import OAI.CategoryTheory.DG.LabelledComparison
import OAI.CategoryTheory.DG.PointwiseSplitExtension

/-!
Labellings and comparisons descend along functors that induce localization on the categories of
active arrows.
-/

/-! ## Strict descent -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

variable {J : Type} [SmallCategory J] [HasProjections J]

variable {K : Type} [SmallCategory K] [HasProjections K] {F : K ⥤ J}
    (h : PreservesSlots F) (W : MorphismProperty (ActiveCat K)) [h.activeCat.IsLocalization W]

include h W

namespace DiagramLabelling

variable {X Y : SplitDiagram J MarkedDG} {L M : SplitDiagram J Type}
  {s : DiagramLabelling X L} {t : DiagramLabelling Y M}
  {f : X ⟶ Y} {g : L ⟶ M}

lemma bijective_restrict :
    Function.Bijective (fun u : s.Hom t f g => u.restrict h.toPreservesCuts) := by
  constructor
  · intro u v eq
    exact Hom.total_ext ((h.fullLocalization LabelledDG W).map_injective
      (congrArg Hom.total eq))
  · intro v
    let ff := h.fullLocalization LabelledDG W
    let p : s.total ⟶ t.total := ff.preimage v.total
    have eq : (h.pull LabelledDG).map p = v.total := ff.map_preimage _
    have b : (base J).map p = f :=
      (h.fullLocalization MarkedDG W).map_injective (congrArg (base K).map eq)
    have l : (label J).map p = g :=
      (h.fullLocalization Type W).map_injective (congrArg (label K).map eq)
    refine ⟨Hom.present p b l, Hom.total_ext ?_⟩
    change (h.pull LabelledDG).map (Hom.present p b l).total = v.total
    rw [Hom.total_present, eq]

lemma descend
    (t : DiagramLabelling (h.pullObj X) (h.pullObj L)) :
    ∃ s : DiagramLabelling X L,
      Nonempty ((s.restrict h.toPreservesCuts).Hom t (𝟙 _) (𝟙 _)) := by
  have inverts : W.IsInvertedBy t.total.activeCat :=
    fun _ _ f hf => LabelledDG.iso_of_iso _
      (h.localization_pull W X f hf) (h.localization_pull W L f hf)
  obtain ⟨S, ⟨e⟩⟩ := h.localization_exists W inverts
  obtain ⟨b, eb⟩ := LabelledDG.triangle (h.fullLocalization MarkedDG W)
    (x := X) (y := (base J).obj S) ((base K).mapIso e.symm) (Iso.refl _)
  obtain ⟨l, el⟩ := LabelledDG.triangle (h.fullLocalization Type W)
    (x := L) (y := (label J).obj S) ((label K).mapIso e.symm) (Iso.refl _)
  obtain ⟨s, i, ib, il⟩ := exists_liftIso S b l
  refine ⟨s, ⟨Hom.present ((h.pull LabelledDG).map i.hom ≫ e.inv) ?_ ?_⟩⟩
  · change (h.pull MarkedDG).map ((base J).map i.hom) ≫ (base K).map e.inv = _
    rw [ib]
    exact eb
  · change (h.pull Type).map ((label J).map i.hom) ≫ (label K).map e.inv = _
    rw [il]
    exact el

end DiagramLabelling

namespace LabelledComparison
variable {P X Y : SplitDiagram J MarkedDG}
    {a : LabelledComparison X P} {b : LabelledComparison Y P}
    {f : X ⟶ Y}

lemma bijective_restrict :
    Function.Bijective (fun u : a.Hom b f => u.restrict h.toPreservesCuts) := by
  have bij := DiagramLabelling.bijective_restrict h W
    (s := a.labelling) (t := b.labelling) (f := f) (g := 𝟙 _)
  constructor
  · intro u v eq
    exact Hom.ext (bij.1 (congrArg Hom.labelling eq))
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := bij.2 s
    exact ⟨⟨t, (h.fullLocalization MarkedDG W).map_injective hs⟩, rfl⟩

private lemma fixesLabels_aux {L : SplitDiagram J Type} (q : L ⟶ L)
    (r : ∀ x z, q.app (F.obj x) z = z) :
    q = 𝟙 _ :=
  (h.fullLocalization Type W).map_injective
    (SplitDiagram.Hom.ext (funext fun x => ConcreteCategory.hom_ext _ _ (r x)))

lemma descend (b : LabelledComparison (h.pullObj X) (h.pullObj P)) :
    ∃ a : LabelledComparison X P,
      Nonempty ((a.restrict h.toPreservesCuts).Hom b (𝟙 _)) := by
  obtain ⟨s, ⟨u⟩⟩ :=
    DiagramLabelling.descend h W (L := (DiagramLabelling.labels J).obj P) b.labelling
  have := Localization.essSurj h.activeCat W
  have rich : s.EssentiallySurjective := s.essentiallySurjective_of_restrict h.toPreservesCuts
    (u.essentiallySurjective_left (DiagramLabelling.qff_id _) (fun _ => Function.surjective_id) b.essentiallySurjective)
  let t : DiagramLabelling (h.pullObj X) ((DiagramLabelling.labels K).obj (h.pullObj P)) :=
    s.restrict h.toPreservesCuts
  change t.Hom b.labelling (𝟙 _) (𝟙 _) at u
  have := u.induced_iso (DiagramLabelling.qff_id _) (DiagramLabelling.bij_id _)
  obtain ⟨link, sq⟩ := LabelledDG.triangle (h.fullLocalization MarkedDG W)
    (x := P) (y := s.induced) (asIso u.induced) b.isoToInduced
  have over : ∀ x z, (link.hom.app x).obj z = z :=
    (fixesLabels_iff _).mpr <| fixesLabels_aux h W _
      (fixesLabels_of_square (s := t) (b := b) ((h.pull MarkedDG).map link.hom) u sq)
  exact ⟨⟨s, rich, link, over⟩, ⟨⟨u, sq⟩⟩⟩

end LabelledComparison

lemma strictLiftFamily.complete (P : SplitDiagram J MarkedDG) :
    (strictLiftFamily.carry h.toPreservesCuts P).FiberwiseEquivalence where
  bijective_map := LabelledComparison.bijective_restrict h W
  essentiallySurjective {X} := LabelledComparison.descend h W (X := X.named)

end

/-! ## Homotopical descent for `StrictLifts` under cover hypotheses -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace Displayed

variable {C : Type*} {D : Type*} {E : Type*} [Category* C] [Category* D] [Category* E]

section
variable [Relative C] {W : Displayed C} (Q : ObjectProperty C)

def insertFullSubcat (o : ∀ x : W.Total, Q x.base)
    (w : ∀ ⦃x y : W.Total⦄ (f : x ⟶ y), WeakEq f.base) :
    W.Total ⥤ (W.pull (FullSubcat.forget Q)).Total where
  obj x := ⟨⟨x.base, o x⟩, x.val⟩
  map f := ⟨⟨f.base, w f⟩, f.val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma zigzagEquivalence_fullSubcat (o : ∀ x : W.Total, Q x.base)
    (w : ∀ ⦃x y : W.Total⦄ (f : x ⟶ y), WeakEq f.base) :
    ZigzagEquivalence (W.cart (FullSubcat.forget Q)).total :=
  ⟨insertFullSubcat Q o w, Zigzag.refl (𝟭 _), Zigzag.refl (𝟭 _)⟩

end

namespace DisplayedFunctor

variable {W : Displayed C} {V : Displayed D} {F : C ⥤ D}

def changeSource (r : W.DisplayedFunctor V F) (G : E ⥤ C) :
    (W.pull G).DisplayedFunctor V (G ⋙ F) where
  obj := r.obj
  map := r.map
  map_id' x e := r.map_id' x (by rw [e, G.map_id])
  map_comp' a b e := r.map_comp' a b (by rw [← G.map_comp, e])

lemma FiberwiseEquivalence.changeSource {r : W.DisplayedFunctor V F} (h : r.FiberwiseEquivalence)
    (G : E ⥤ C) : (r.changeSource G).FiberwiseEquivalence where
  bijective_map := h.bijective_map
  essentiallySurjective := h.essentiallySurjective

variable [Relative D] {Q : ObjectProperty D}
    (o : ∀ i, Q (F.obj i))
    (w : ∀ ⦃i j : C⦄ (f : i ⟶ j), WeakEq (F.map f))

def intoFullSubcat (r : W.DisplayedFunctor V F) :
    W.DisplayedFunctor (V.pull (FullSubcat.forget Q)) (FullSubcat.lift F o @w) where
  obj := r.obj
  map := r.map
  map_id' := r.map_id'
  map_comp' := r.map_comp'

lemma FiberwiseEquivalence.intoFullSubcat {r : W.DisplayedFunctor V F}
    (h : r.FiberwiseEquivalence) :
    (r.intoFullSubcat o w).FiberwiseEquivalence where
  bijective_map := h.bijective_map
  essentiallySurjective := h.essentiallySurjective

lemma FiberwiseEquivalence.zigzagEquivalence_fullSubcat {r : W.DisplayedFunctor V F}
    (h : r.FiberwiseEquivalence)
    (flat : (V.pull (FullSubcat.forget Q)).GroupoidalBifibration)
    (obj : ∀ x : V.Total, Q x.base)
    (arr : ∀ ⦃x y : V.Total⦄ (f : x ⟶ y), WeakEq f.base)
    (f : ZigzagEquivalence (FullSubcat.lift F o @w)) :
    ZigzagEquivalence r.total :=
  ((h.intoFullSubcat o w).zigzagEquivalence flat f).comp
    (Displayed.zigzagEquivalence_fullSubcat Q obj arr)

end DisplayedFunctor
end Displayed

attribute [local instance] DGCat.relativeDK

namespace StrictLifts

variable {J K : Type} [SmallCategory J] [HasProjections J] [SmallCategory K] [HasProjections K]
    {F : K ⥤ J}

lemma zigzagEquivalence_fullSubcat (P : SplitDiagram J MarkedDG)
    (Q : ObjectProperty (SplitDiagram J DG.DGCat))
    (obj : ∀ x : StrictLifts P, Q x.base) :
    ZigzagEquivalence ((strictLiftFamily P).cart (FullSubcat.forget Q)).total :=
  Displayed.zigzagEquivalence_fullSubcat Q obj fun _ _ f => dk f

/-- Descent from realizations in an arbitrary category. -/
lemma zigzagEquivalence_of (h : PreservesSlots F)
    (W : MorphismProperty (ActiveCat K)) [h.activeCat.IsLocalization W]
    (P : SplitDiagram J MarkedDG)
    {C : Type*} [Category* C] (E : C ⥤ SplitDiagram J DG.DGCat)
    (Q : ObjectProperty (SplitDiagram K DG.DGCat))
    (obj : ∀ x : StrictLifts (h.pullObj P), Q x.base)
    (o : ∀ i, Q ((E ⋙ h.pull DG.DGCat).obj i))
    (w : ∀ ⦃i j : C⦄ (f : i ⟶ j), WeakEq ((E ⋙ h.pull DG.DGCat).map f))
    (whisper : ZigzagEquivalence (FullSubcat.lift (E ⋙ h.pull DG.DGCat) o @w)) :
    ZigzagEquivalence (((strictLiftFamily P).cart E).total ⋙ restrict h.toPreservesCuts P) :=
  ((strictLiftFamily.complete h W P).changeSource E).zigzagEquivalence_fullSubcat o w
    (strictLiftFamily.flat (h.pullObj P) (FullSubcat.forget Q) (fun _ _ f => f.prop))
    obj (fun _ _ f => dk f) whisper

lemma inverts {P : SplitDiagram J MarkedDG} (x : StrictLifts P)
    {W : MorphismProperty (ActiveCat J)}
    (p : ∀ ⦃i j : ActiveCat J⦄ (f : i ⟶ j), W f → MarkedDG.DKEquivalence (P.activeCat.map f)) :
    SplitDiagram.inverts DG.DGCat W x.base :=
  fun _ _ f hf => (dk_map_iff x f.active).mpr (p f hf)

open Limits in
/-- In the sparse case an envelope cover always gives `StrictLifts` descent. -/
lemma zigzagEquivalence_of_covers
    [HasLimitsOfSize.{0, 0} DG.DGCat] [HasColimitsOfSize.{0, 0} DG.DGCat]
    [HasCofFactorization DG.DGCat] [CofCategory DG.DGCat] [Finality DG.DGCat]
      [CofibrantUnit DG.DGCat]
    [FlatSections DG.DGCat] [MatchingAcyclicity DG.DGCat] [LeftProper DG.DGCat]
    (h : PreservesSlots F) (c : AsphericCover h.activeCat) (sk : AsphericNullary K)
      (sj : AsphericNullary J)
    (P : SplitDiagram J MarkedDG) :
    ZigzagEquivalence (restrict h.toPreservesCuts P) := by
  have := c.isLocalization
  apply (zigzagEquivalence_fullSubcat P ⊤ (fun _ => trivial)).right_iff.mp
  exact zigzagEquivalence_of h (verticals h.activeCat) P (FullSubcat.forget ⊤)
    (SplitDiagram.inverts DG.DGCat (verticals h.activeCat))
    (fun x => inverts x fun _ _ f hf =>
      have := h.localization_pull (verticals h.activeCat) P f hf
      MarkedDG.dk_of_iso _)
    (fun i => inverts_verticals h.activeCat i.val.activeCat)
    (fun _ _ f => h.homotopical_pull DG.DGCat f.prop)
    (h.zigzagEquivalence_of_covers DG.DGCat c sk sj)

end StrictLifts

end

end OAI.CategoryTheory.DG
