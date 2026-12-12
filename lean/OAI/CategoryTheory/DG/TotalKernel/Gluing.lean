import OAI.CategoryTheory.DG.TotalKernel.Collage
import OAI.CategoryTheory.DG.TotalKernel.CollageMaps
import OAI.CategoryTheory.DG.VerticalFactorization

/-!
Collages and vertical factorizations compare a birepresentable kernel with a diagonal kernel.
-/

/-! Vertical factorization system for `TotalKernel`. -/

namespace OAI.CategoryTheory.DG.TotalKernel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open _root_.OAI.CategoryTheory.DG.DGCat BigradedDG.Morita.Bimodule
open MonoidalCategory

open Limits TotalRepOver MorphismProperty

private abbrev tensorBase := MonoidalCategory.tensor DG.DGCat

variable {X Y : TotalKernel}

section
variable {J : Type} [SmallCategory J]
local notation "F" => CategoryTheory.Prod.fst DG.DGCat DG.DGCat
local notation "G" => CategoryTheory.Prod.snd DG.DGCat DG.DGCat

instance : HasLimitsOfShape J (DG.DGCat × DG.DGCat) where
  has_limit R := by
    let c := limit.cone (R ⋙ F)
    let d := limit.cone (R ⋙ G)
    let h := limit.isLimit (R ⋙ F)
    let k := limit.isLimit (R ⋙ G)
    let b : Cone R :=
      ⟨(c.pt, d.pt),
       { app := fun i => ⟨c.π.app i, d.π.app i⟩
         naturality := fun _ _ f => Prod.ext (c.π.naturality f) (d.π.naturality f) }⟩
    exact ⟨⟨b, fun s => ⟨h.lift ((F).mapCone s), k.lift ((G).mapCone s)⟩,
      fun _ _ => Prod.ext (h.fac ..) (k.fac ..),
      fun s _ e => Prod.ext
        (h.uniq ((F).mapCone s) _ fun i => congrArg Prod.fst (e i))
        (k.uniq ((G).mapCone s) _ fun i => congrArg Prod.snd (e i))⟩⟩

instance : HasColimitsOfShape J (DG.DGCat × DG.DGCat) where
  has_colimit R := by
    let c := colimit.cocone (R ⋙ F)
    let d := colimit.cocone (R ⋙ G)
    let h := colimit.isColimit (R ⋙ F)
    let k := colimit.isColimit (R ⋙ G)
    let b : Cocone R :=
      ⟨(c.pt, d.pt),
       { app := fun i => ⟨c.ι.app i, d.ι.app i⟩
         naturality := fun _ _ f => Prod.ext (c.ι.naturality f) (d.ι.naturality f) }⟩
    exact ⟨⟨b, fun s => ⟨h.desc ((F).mapCocone s), k.desc ((G).mapCocone s)⟩,
      fun _ _ => Prod.ext (h.fac ..) (k.fac ..),
      fun s _ e => Prod.ext
        (h.uniq ((F).mapCocone s) _ fun i => congrArg Prod.fst (e i))
        (k.uniq ((G).mapCocone s) _ fun i => congrArg Prod.snd (e i))⟩⟩

end

instance : HasLimitsOfSize.{0, 0} (DG.DGCat × DG.DGCat) := ⟨fun _ _ => inferInstance⟩

instance : HasColimitsOfSize.{0, 0} (DG.DGCat × DG.DGCat) := ⟨fun _ _ => inferInstance⟩

local instance : (trivialFib DG.DGCat).ContainsIdentities := by
  rw [← rlp_eq_of_wfs (cof DG.DGCat) (trivialFib DG.DGCat)]; infer_instance

private lemma trivialFib_eq :
    verticalTrivialFibration tensorBase =
      (isomorphisms _).inverseImage (π tensorBase) ⊓
      (trivialFib DG.DGCat).inverseImage collageFunctor := by
  ext X Y f
  change _ ↔ IsIso f.base ∧ trivialFib _ (collageFunctor.map f)
  rw [verticalTrivialFibration_iff, trivialFib_collageFunctor]
  refine and_congr_right fun h => ?_
  have : IsIso f.base.1 :=
    inferInstanceAs (IsIso ((CategoryTheory.Prod.fst _ _).map f.base))
  have : IsIso f.base.2 :=
    inferInstanceAs (IsIso ((CategoryTheory.Prod.snd _ _).map f.base))
  exact ⟨fun h => ⟨(trivialFib DG.DGCat).of_isIso _, (trivialFib DG.DGCat).of_isIso _,
        fun a b => h (a, b)⟩,
    fun h i => h.2.2 i.1 i.2⟩

instance : HasCofFactorization TotalKernel where
  tf := verticalTrivialFibration tensorBase
  retract := by rw [trivialFib_eq]; infer_instance
  seq := by
    rw [trivialFib_eq]
    have := stable_preserved (M := isomorphisms _) ℕ (π tensorBase)
    have := stable_preserved (M := trivialFib DG.DGCat) ℕ collageFunctor
    constructor
    intro _ _ _ _ k l f hf g w
    exact ⟨IsStableUnderColimitsOfShape.condition _ _ _ _ k l f (fun i => (hf i).1) g w,
      IsStableUnderColimitsOfShape.condition _ _ _ _ k l f (fun i => (hf i).2) g w⟩

lemma trivialFib_iff (f : X ⟶ Y) :
    trivialFib TotalKernel f ↔ IsIso f.base ∧ trivialFib _ f.hom := .rfl

private lemma pair_lift {A B S T : DG.DGCat × DG.DGCat} {i : A ⟶ B} {p : S ⟶ T}
    (h : HasLiftingProperty i.1 p.1) (k : HasLiftingProperty i.2 p.2) :
    HasLiftingProperty i p := by
  constructor
  intro u v s
  let a : CommSq u.1 i.1 p.1 v.1 := ⟨congrArg Prod.fst s.w⟩
  let b : CommSq u.2 i.2 p.2 v.2 := ⟨congrArg Prod.snd s.w⟩
  exact ⟨⟨⟨⟨a.lift, b.lift⟩, Prod.ext a.fac_left b.fac_left,
    Prod.ext a.fac_right b.fac_right⟩⟩⟩

lemma cof_collageFunctor {i : X ⟶ Y} (h : cof TotalKernel i)
    (e : cof DG.DGCat i.base.1) (w : cof DG.DGCat i.base.2) :
    cof DG.DGCat (collageFunctor.map i) := by
  intro S T p hp
  have : trivialFib DG.DGCat (opp.map p) := ⟨hp.1, fun a b => hp.2 b a⟩
  exact (collageAdjunction.hasLiftingProperty_iff i p).mpr
    (lifting_via_verticalTrivialFibration h (fun a => hp.2 a.2 a.1) (pair_lift (e _ hp) (w _ this)))

section
variable (C : Type*) [Category* C]

@[implicit_reducible]
private def isoFactorization : HasCofFactorization C where
  tf := isomorphisms C
  factor := ⟨⟨⟨Arrow.rightFunc, Arrow.leftToRight, 𝟙 _, comp_id _,
    (fun _ _ _ p (_ : IsIso p) => by infer_instance), fun _ => IsIso.id _⟩⟩⟩

end

instance : MatchingAcyclicity TotalKernel := by
  let : HasCofFactorization (DG.DGCat × DG.DGCat) := isoFactorization _
  have : MatchingAcyclicity (DG.DGCat × DG.DGCat) := matchingAcyclicity_of_isIso (fun _ _ _ h => h)
  exact TotalRepOver.matchingAcyclicity tensorBase (fun _ _ _ => Iff.rfl)

end

end OAI.CategoryTheory.DG.TotalKernel

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits

open MonoidalCategory

namespace SplitDiagram

section
variable {C : Type*} [Category* C]
    {I : Type} [SmallCategory I] {X : C}

private def cofan_components {c : Cocone ((Functor.const I).obj X)}
    (h : IsColimit c) {Y : CategoryTheory.ConnectedComponents I → C}
    (e : ∀ s, X ≅ Y s) (g : ∀ s, Y s ⟶ c.pt)
    (t : ∀ (s : CategoryTheory.ConnectedComponents I), (e s).hom ≫ g s = c.ι.app (Quotient.out s)) :
    IsColimit (Cofan.mk _ g) := by
  let π := @CategoryTheory.ConnectedComponents.mk I _
  have leg (i : I) : (e (π i)).hom ≫ g (π i) = c.ι.app i := by
    rw [t]
    have w {i j : I} (f : i ⟶ j) : c.ι.app j = c.ι.app i :=
      (id_comp _).symm.trans (c.w f)
    have v {i j : I} (z : Zigzag i j) : c.ι.app i = c.ι.app j := by
      induction z with
      | refl => rfl
      | tail _ a ih =>
        rcases a with ⟨f⟩ | ⟨f⟩
        · exact ih.trans (w f.some).symm
        · exact ih.trans (w f.some)
    exact v (Quotient.exact (Quotient.out_eq (π i)))
  let p (d : Cofan Y) : Cocone ((Functor.const I).obj X) := {
    pt := d.pt
    ι := {
      app i := (e (π i)).hom ≫ d.inj (π i)
      naturality i j f := by
        have u : π i = π j := Quotient.sound (Zigzag.of_hom f)
        change 𝟙 X ≫ (e (π j)).hom ≫ d.inj (π j) = ((e (π i)).hom ≫ d.inj (π i)) ≫ 𝟙 _
        rw [id_comp, comp_id, u]
    }
  }
  refine Cofan.IsColimit.mk _ (fun d => h.desc (p d)) ?_ ?_
  · intro d s
    apply (cancel_epi (e s).hom).mp
    change _ ≫ g _ ≫ _ = _
    rw [← assoc, t, h.fac]
    change (e (π (Quotient.out s))).hom ≫ _ = _
    rw [show π (Quotient.out s) = s from Quotient.out_eq s]
  · intro d m r
    change ∀ s, g s ≫ m = d.inj s at r
    exact h.uniq (p d) m (fun i => by rw [← leg, assoc, r])

end

variable {J : Type} [SmallCategory J] [HasProjections J]

abbrev NullaryComponents (x : J) :=
  CategoryTheory.ConnectedComponents (CostructuredArrow (ActiveCat.includeNullary J) ⟨x⟩)

def nullarySource {x : J} (i : NullaryComponents x) : J :=
  (Quotient.out i).left.obj.underlying

lemma nullarySource_empty {x : J} (i : NullaryComponents x) : IsEmpty (Slot (nullarySource i)) :=
  (Quotient.out i).left.property

def entrance {x : J} (i : NullaryComponents x) : nullarySource i ⟶ x :=
  (Quotient.out i).hom.underlying

lemma active_entrance {x : J} (i : NullaryComponents x) : Active (entrance i) :=
  SplitExtension.Initial.active _

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C]

/-- At any initial `SplitDiagram`, active maps from component representatives form a coproduct
(of their sources). -/
def initialEntrances {X : SplitDiagram J C} (h : IsInitial X) (x : J) :
    IsColimit (Cofan.mk _ fun i : NullaryComponents x => X.map (active_entrance i)) := by
  have := fillLan h
  let c :
      Cocone ((Functor.const (CostructuredArrow (ActiveCat.includeNullary J) (⟨x⟩))).obj (𝟙_ C)) :=
    (Functor.LeftExtension.mk X.activeCat X.fill).coconeAt ⟨x⟩
  let hc : IsColimit c :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension X.activeCat X.fill ⟨x⟩
  exact cofan_components hc (fun i => (X.unit (nullarySource_empty i)).symm)
    (fun i => X.map (active_entrance i)) (fun _ => rfl)

end SplitDiagram

/-! ## Coproducts of localizations -/

section

variable {I : Type} {A B : I → DG.DGCat} {c : Cofan A} {d : Cofan B}
  {f : ∀ i, A i ⟶ B i} {g : c.pt ⟶ d.pt}
  {S : ∀ i, Denominators (A i)}

open Cofan.IsColimit

private lemma desc_exists (hc : IsColimit c) {X : DG.DGCat} (k : ∀ i, A i ⟶ X) :
    ∃ v : c.pt ⟶ X, ∀ i, c.inj i ≫ v = k i :=
  ⟨desc hc k, fac hc k⟩

private lemma invertsOn_coproduct {X : DG.DGCat} {g : c.pt ⟶ X} :
    InvertsClasses (⋃ i, (S i).image (c.inj i)) g ↔
    ∀ i, InvertsClasses (S i) (c.inj i ≫ g) := by
  simp_rw [invertsClasses_comp]
  exact ⟨fun h i s p => h s (Set.mem_iUnion_of_mem i p), fun h s p =>
    (Set.mem_iUnion.mp p).elim fun i q => h i s q⟩

theorem LocalizingCell.coproduct (hc : IsColimit c) (hd : IsColimit d)
    (w : ∀ i, c.inj i ≫ g = f i ≫ d.inj i)
    (h : ∀ i, LocalizingCell (S i) (f i)) :
    LocalizingCell (⋃ i, (S i).image (c.inj i)) g where
  inverts := invertsOn_coproduct.mpr fun i => by rw [w]; exact (h i).inverts.post _
  extend t p := by
    choose k r using fun i => (h i).extend _ (invertsOn_coproduct.mp p i)
    obtain ⟨v, e⟩ := desc_exists hd k
    exact ⟨v, hom_ext hc _ _ (fun i => by rw [← assoc, w, assoc, e, r])⟩
  liftSq t p u e ht hp := by
    choose k l r using fun i => (h i).liftSq _ p (d.inj i ≫ u)
      (by rw [← assoc, ← w, assoc, e, assoc]) (invertsOn_coproduct.mp ht i) hp
    obtain ⟨v, hv⟩ := desc_exists hd k
    exact ⟨v, hom_ext hc _ _ (fun i => by rw [← assoc, w, assoc, hv, l]),
      hom_ext hd _ _ (fun i => by rw [← assoc, hv, r])⟩

variable [Relative DG.DGCat] [CofCategory DG.DGCat] [LeftProper DG.DGCat] [HasDGLocalization]
    [MorphismProperty.IsStableUnderCoproducts.{0} (equivs DG.DGCat)]

/-- Coproducts of localizations are localizations. -/
theorem Localizes.coproduct (hc : IsColimit c) (hd : IsColimit d)
    (w : ∀ i, c.inj i ≫ g = f i ≫ d.inj i)
    (h : ∀ i, Localizes (S i) (ho (f i))) :
    Localizes (⋃ i, (S i).image (c.inj i)) (ho g) := by
  choose k r using fun i => (S i).localizingCell_invert.extend _ (invertsDerived_ho.mp (h i).inverts)
  have wk (i) : WeakEq (k i) :=
    CofCategory.sat _ ((S i).localizes_invert.isIso_of_fac (h i) (by rw [← ho_comp, r]))
  let a : I → DGCat := fun i => (S i).target

  let ha := coproductIsCoproduct a
  obtain ⟨l, hl⟩ := desc_exists hc (fun i => (S i).invert ≫ Sigma.ι a i)
  obtain ⟨v, hv⟩ := desc_exists ha (fun i => k i ≫ d.inj i)
  have vl : l ≫ v = g := by
    refine Cofan.IsColimit.hom_ext hc _ _ (fun i => ?_)
    rw [w, ← assoc, hl, assoc]
    erw [hv i]
    rw [← assoc, r]
  rw [← vl, ho_comp]
  have wv : WeakEq v :=
    MorphismProperty.IsStableUnderColimitsOfShape.condition (W := equivs DG.DGCat)
      _ _ _ _ ha hd (Discrete.natTrans (fun i => k i.as)) (fun i => wk _) v (fun i => hv i.as)
  have := wv.isIso
  exact (LocalizingCell.coproduct hc ha hl (fun i => (S i).localizingCell_invert)).localizes.post _

end

/-! ## Framing adjunction -/

attribute [local instance] DGCat.relativeDK

namespace TotalKernel

variable {J : Type} [SmallCategory J] [HasProjections J]

private lemma dkEquivalence_blank {U K : SplitDiagram J TotalKernel} (g : U ⟶ K)
    {x : J} (e : IsEmpty (Slot x)) :
    DKEquivalence (g.app x) := by
  have : IsIso (g.app x ≫ (K.unit e).hom) := by
    rw [g.unit]
    infer_instance
  have := IsIso.of_isIso_comp_right (g.app x) (K.unit e).hom
  exact dkEquivalence_iso (g.app x)

variable {L : TotalKernel ⥤ DG.DGCat} (adj : L ⊣ diag)
    (fr : ∀ X, CollageMap (adj.unit.app X))

open SplitDiagram

/-- Pointwise comparison collapsing blank intervals. -/
abbrev comparisonToAdjoint (K : SplitDiagram J TotalKernel) (x : J) :
    L.obj (K.obj x) ⟶ ((leftPost J adj).obj K).obj x :=
  ((normalizeMap J adj).app K).app ⟨x⟩

lemma unit_comparisonToAdjoint (K : SplitDiagram J TotalKernel) (x : J) :
    adj.unit.app (K.obj x) ≫ diag.map (comparisonToAdjoint adj K x) =
      ((leftPostAdj J adj).unit.app K).app x :=
  NatTrans.congr_app (normalizeMap_unit adj K) ⟨x⟩

include fr

lemma localizes_comparisonToAdjoint_blank (K : SplitDiagram J TotalKernel) {x : J}
    (e : IsEmpty (Slot x)) :
    Localizes (universalDenominators (adj.unit.app (K.obj x)))
      (ho (comparisonToAdjoint adj K x)) := by
  have p := dkEquivalence_blank ((leftPostAdj J adj).unit.app K) e
  have s : Birepresentable (K.obj x) :=
    p.birepresentable.mp (birepresentable_diag _)
  rw [(fr _).criterion s, unit_comparisonToAdjoint]
  exact p

def localizingFamily (K : SplitDiagram J TotalKernel) (x : J) : Denominators (L.obj (K.obj x)) :=
  ⋃ i : NullaryComponents x,
    (universalDenominators (adj.unit.app (K.obj (nullarySource i)))).image
      (L.map (K.map (active_entrance i)))

lemma localizes_comparisonToAdjoint_initial {U : SplitDiagram J TotalKernel} (hu : IsInitial U)
    (x : J) :
    Localizes (localizingFamily adj U x) (ho (comparisonToAdjoint adj U x)) := by
  have := adj.leftAdjoint_preservesColimits.{0, 0}
  let hc := Cofan.isColimitMapCoconeEquiv L _ _
    (isColimitOfPreserves L (initialEntrances hu x))
  have := (leftPostAdj J adj).leftAdjoint_preservesColimits.{0, 0}
  let hd := initialEntrances (hu.isInitialObj (leftPost J adj)) x
  exact Localizes.coproduct hc hd
    (fun i => ((normalizeMap J adj).app U).naturality ⟨SplitDiagram.entrance i, active_entrance i⟩)
    (fun i => localizes_comparisonToAdjoint_blank adj fr U (nullarySource_empty i))

omit fr in
lemma localizingFamily_images {U K : SplitDiagram J TotalKernel} (g : U ⟶ K)
    (h : BirepresentableDiagram K) (x : J) :
    (localizingFamily adj U x).image (L.map (g.app x)) ⊆ universalDenominators
      (adj.unit.app (K.obj x)) := by
  rintro _ ⟨d, p, rfl⟩
  obtain ⟨i, v, t, rfl⟩ := Set.mem_iUnion.mp p
  rw [← HomogeneousClass.map_comp, ← Functor.map_comp, g.natural]
  let m := g.app (nullarySource i) ≫ K.map (active_entrance i)
  have k : PreservesBiuniversal m :=
    (dkEquivalence_blank g (nullarySource_empty i)).preservesBiuniversal.comp (h.preservesBiuniversal _)
  refine universalDenominators_pre k _ ?_
  have e := adj.unit.naturality m
  rw [Functor.id_map] at e
  rw [e]
  exact image_universalDenominators _ (L.map m) ⟨_, t, rfl⟩

theorem pointwiseCollageMap {U K : SplitDiagram J TotalKernel} (hu : IsInitial U)
    (g : U ⟶ K) (h : BirepresentableDiagram K) (c : ∀ x, cof DG.DGCat (L.map (g.app x))) :
    PointwiseCollageMap ((leftPostAdj J adj).unit.app K) := by
  intro x
  rw [← unit_comparisonToAdjoint]
  exact (fr _).post_loc
    ((localizes_comparisonToAdjoint_initial adj fr hu x).push_of_cof_right (c x)
      (((normalizeMap_push adj g).map ((evaluation (ActiveCat J) DG.DGCat).obj ⟨x⟩)).flip))
    (localizingFamily_images adj g h x)

end TotalKernel

variable {J : Type} [SmallCategory J] [HasProjections J]

namespace RepDiagram

universe v u
variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    {Q : D ⥤ DG.DGCat} [Q.Braided]

lemma initial_split {U : SplitDiagram J (TotalRepOver Q)} (h : IsInitial U)
    {A : SplitDiagram J D} (p : A ⟶ baseDiagram U) :
    ∃ k : baseDiagram U ⟶ A, k ≫ p = 𝟙 _ := by
  let g := pullMap p (pack U)
  have e : h.to _ ≫ g.total = 𝟙 U := h.hom_ext ..
  exact ⟨baseDiagramMap (h.to (pull p (pack U)).total), congrArg baseDiagramMap e⟩

lemma liftBaseIso {A : SplitDiagram J D} {X : RepDiagram Q A} {R : SplitDiagram J (TotalRepOver Q)}
    (g : R ⟶ X.total) (h : IsIso (baseDiagramMap g)) :
    ∃ (Y : RepDiagram Q A) (b : Y ⟶ X) (k : Y.total ⟶ R),
      IsIso k ∧ b.total = k ≫ g := by
  let p : A ⟶ baseDiagram R := inv (baseDiagramMap g)
  let k := pullMap p (pack R)
  have hk : IsIso k.total := by
    have c := cart_baseFunctor (pull_cart p (pack R))
    exact c.isIso (inferInstanceAs (IsIso (inv (baseDiagramMap g))))
  refine ⟨_, Hom.of (k.total ≫ g) ?_, _, hk, Hom.of_total ..⟩
  exact IsIso.inv_hom_id (baseDiagramMap g)

end RepDiagram

namespace TotalKernel

open SplitDiagram RepDiagram

private lemma iso_initial {C : Type*} [Category* C] [HasInitial C] {X : C}
    (k : X ⟶ ⊥_ C) (e : k ≫ initial.to X = 𝟙 X) :
    IsIso (initial.to X) :=
  ⟨k, initial.hom_ext .., e⟩

/-- The two bases of the initial `TotalKernel` `SplitDiagram` are initial. -/
lemma bases_initial {U : SplitDiagram J TotalKernel} (h : IsInitial U) :
    IsIso (initial.to (baseDiagram U).fst) ∧ IsIso (initial.to (baseDiagram U).snd) := by
  obtain ⟨k, e⟩ := initial_split h
    ((initial.to (baseDiagram U).fst).zip (initial.to (baseDiagram U).snd))
  exact ⟨iso_initial k.fst (congrArg SplitDiagram.Hom.fst e),
    iso_initial k.snd (congrArg SplitDiagram.Hom.snd e)⟩

/-! ## Gluing actual kernels -/

variable {A B : SplitDiagram J DG.DGCat}

lemma collageAdjunction_collageMap (X : TotalKernel) :
    CollageMap (collageAdjunction.unit.app X) := by
  rw [collageAdjunction_unit]
  exact {
    quasi := fun p => WeakEq.id (X.value p.1 p.2)
    right_qff := fun b b' => WeakEq.id (X.base.2.homComplex b b')
    joint := fun
      | .inl b => .inr ⟨b, .refl _ _⟩
      | .inr a => .inl ⟨a, .refl _ _⟩
  }

theorem pointwiseCollageMap_collageAdjunction {K : KernelDiagram A B}
    (h : BirepresentableDiagram K.total)
    (n : K.total.UnderlyingCofibrant) (a : A.UnderlyingCofibrant) (b : B.UnderlyingCofibrant) :
    PointwiseCollageMap ((leftPostAdj J collageAdjunction).unit.app K.total) := by
  let U := ⊥_ (SplitDiagram J TotalKernel)
  let hu : IsInitial U := initialIsInitial
  let g := initial.to K.total
  refine pointwiseCollageMap collageAdjunction collageAdjunction_collageMap hu g h (fun x => ?_)
  obtain ⟨_, _⟩ := bases_initial hu
  exact cof_collageFunctor (underlyingCof_app n x)
    (underlyingCof_app (a.from (initialIsInitial.ofIso (asIso (initial.to (baseDiagram U).fst)))
      (baseDiagramMap g).fst) x)
    (underlyingCof_app (b.from (initialIsInitial.ofIso (asIso (initial.to (baseDiagram U).snd)))
      (baseDiagramMap g).snd) x)

private lemma replace_of {X : KernelDiagram A B} {R : SplitDiagram J TotalKernel}
    (n : R.UnderlyingCofibrant) (g : R ⟶ X.total) (hg : objectwiseTrivialFib _ _ g) :
    ∃ (Y : KernelDiagram A B) (b : Y ⟶ X), Y.total.UnderlyingCofibrant ∧ ∀ x, WeakEq (b.app x) := by
  obtain ⟨Y, b, k, i, e⟩ :=
    liftBaseIso g (SplitDiagram.iso_of_pointwise fun x => ((trivialFib_iff _).mp (hg x)).1)
  refine ⟨Y, b, n.target ((underlyingCof _ _).of_isIso (inv k)), fun x => ?_⟩
  have p : TotalRepOver.FiberQuasi (g.app x) := trivialFib_weakEq ((trivialFib_iff _).mp (hg x)).2
  have ki : IsIso (k.app x) := inferInstanceAs (IsIso
    (((evaluation _ _).obj (⟨x⟩ : ActiveCat J)).map ((SplitDiagram.forget _ _).map k)))
  change TotalRepOver.FiberQuasi (b.total.app x)
  rw [e]
  exact (TotalRepOver.FiberQuasi.ofIso _).comp p

lemma replacement (X : KernelDiagram A B) :
    ∃ (Y : KernelDiagram A B) (b : Y ⟶ X), Y.total.UnderlyingCofibrant ∧ ∀ x, WeakEq (b.app x) :=
  replace_of (underlyingCofibrant_replacement X.total) _ (objectwiseTrivialFib_augmentation X.total)

theorem exists_commonModel (a : A.UnderlyingCofibrant) (b : B.UnderlyingCofibrant) (s : A.Segal)
    (t : B.Segal)
    (K : KernelDiagram A B) (h : BirepresentableDiagram K.total) :
    Nonempty K.CommonModel := by
  obtain ⟨Y, j, n, p⟩ := TotalKernel.replacement K
  have hY : BirepresentableDiagram Y.total := h.pre j.total (fun x =>
    ⟨WeakEq.id (A.obj x), WeakEq.id (B.obj x), p x⟩)
  obtain ⟨_, k, f⟩ := (pointwiseCollageMap_collageAdjunction hY n a b).diagonalize hY
    (fun _ _ _ _ _ c => hY.dkEquivalence_split s t c)
  exact KernelDiagram.commonModel_of_equiv j p k f

end TotalKernel

end

end OAI.CategoryTheory.DG
