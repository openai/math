import Mathlib.CategoryTheory.Monad.Limits
import OAI.CategoryTheory.DG.CellularPushouts
import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.MatchingReplacement
import OAI.CategoryTheory.DG.PreserveHomotopyColimits
import OAI.CategoryTheory.FilteredDG.ComplexLifting
import OAI.CategoryTheory.FilteredDG.GradedCells
import OAI.CategoryTheory.FilteredDG.Limits
import OAI.CategoryTheory.FilteredDG.MonoidalReflection

/-!
Reflection from unrestricted filtrations transfers cofibrations and left properness to categories
with prescribed bounds. Matching maps test lifting conditions on the Hom complexes of finite
diagrams.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace FilteredCat

attribute [local instance] DGCat.relativeDK

variable {c : GradingBounds}

def toGr (c : GradingBounds) : stageZero c ⟶ grTotal c where
  app := Grade.emb
  naturality _ _ f := DGCat.hom_ext (fun _ => rfl) fun a b => CochainMap.eq_of_apply_eq fun x =>
    ((f.filteredMap a b).gr_leadingTerm _ _ x.property).symm

def fromGr (c : GradingBounds) : grTotal c ⟶ stageZero c where
  app := Grade.proj
  naturality A B f := by
    refine DGCat.hom_ext (fun _ => rfl) fun a b => CochainMap.eq_of_apply_eq fun x => ?_
    change (B.filtration _ _).bottom ((f.filteredMap a b).gr x) =
      (f.filteredMap a b).stage 0 ((A.filtration a b).bottom x)
    induction x using (A.filtration a b).gr_induction with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | lc n _ _ =>
      rewrite [PreservesFiltration.gr_leadingTerm]
      by_cases hn : n = 0
      · subst n
        rw [WeightFiltration.bottom_zero, WeightFiltration.bottom_zero]
        rfl
      · rw [WeightFiltration.bottom_pos _ hn, WeightFiltration.bottom_pos _ hn, map_zero]

lemma to_fromGr (A : FilteredCat c) :
    (toGr c).app A ≫ (fromGr c).app A = 𝟙 _ :=
  DGCat.hom_ext (fun _ => rfl) fun a b => CochainMap.eq_of_apply_eq fun x =>
    (A.filtration a b).bottom_zero x.val x.property

def stageZeroRetract (c : GradingBounds) : Retract (stageZero c) (grTotal c) where
  i := toGr c
  r := fromGr c
  retract := NatTrans.ext (funext to_fromGr)

lemma HasTrivialFiltration.from_toGr {A : FilteredCat c} (h : HasTrivialFiltration A) :
    (fromGr c).app A ≫ (toGr c).app A = 𝟙 _ := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => CochainMap.eq_of_apply_eq fun x => ?_
  change (A.filtration a b).lead 0 ((A.filtration a b).bottom x) = x
  induction x using (A.filtration a b).gr_induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | lc n x hx =>
    cases n with
    | zero =>
      rw [WeightFiltration.bottom_zero]
      rfl
    | succ n =>
      rw [WeightFiltration.bottom_pos _ (Nat.succ_ne_zero n), map_zero]
      exact ((A.filtration a b).leadingTerm_zero hx |>.mpr
        (show x ∈ (A.filtration a b).F n by rw [h]; trivial)).symm

def HasTrivialFiltration.grIso {A : FilteredCat c} (h : HasTrivialFiltration A) :
    (stageZero c).obj A ≅ (grTotal c).obj A where
  hom := (toGr c).app A
  inv := (fromGr c).app A
  hom_inv_id := to_fromGr A
  inv_hom_id := h.from_toGr

def HasTrivialFiltration.stageZeroIso {A : FilteredCat c} (h : HasTrivialFiltration A) :
    (stageZero c).obj A ≅ A.underlying where
  hom := (HomSubcategory.stageZero c).incl.app A
  inv := trivialFiltrationLift h
  hom_inv_id := rfl
  inv_hom_id := rfl

local notation "G" => grTotal GradingBounds.full

lemma preservesCof_gr_full : PreservesCof G := by
  unfold PreservesCof
  rw [cof_eq]
  refine smallObjectArgument.preservesCof G (fun _ => inferInstance) ?_
    (fun b => (FilteredCells.ofFilteredBoundary b).cof_gr)
  have h : HasTrivialFiltration (unitObj GradingBounds.full) := fun _ _ _ => rfl
  exact Cofibrant.target CofibrantUnit.cofibrant
    ((cof DG.DGCat).of_isIso (h.stageZeroIso.symm ≪≫ h.grIso).hom)

lemma preservesCof_total_full : PreservesCof (total GradingBounds.full) := by
  unfold PreservesCof
  rw [cof_eq]
  exact smallObjectArgument.preservesCof _ (fun _ => inferInstance) CofibrantUnit.cofibrant
    (fun b => DGCat.cof_cells (FilteredCells.ofFilteredBoundary b).toAttachingCells)

lemma cobases_gr_full : cof _ ≤ CellGenerators.cobases G := by
  rw [cof_eq]
  refine smallObjectArgument.cobases G ?_
  intro X I b Y f
  exact ((FilteredCells.ofFilteredBoundary b).pushout f).flip.preservesColimit_span_iff.mpr
    (((FilteredCells.ofFilteredBoundary b).push_gr f).flip)

instance : LeftProper (FilteredCat GradingBounds.full) where
  cobase {X Y Z W i f g j} sq hi wf := by
    have := cobases_gr_full _ hi f
    exact (weakEq_grTotal g).mp (LeftProper.cobase (sq.map G)
      (preservesCof_gr_full.map hi) ((weakEq_grTotal f).mpr wf))

lemma trivialFib_weakEq : FilteredCat.trivialFib c ≤ equivs (FilteredCat c) :=
  fun _ _ f h => (weakEq_grTotal f).mp (DG.trivialFib_weakEq ((trivialFib_gr f).mpr h))

open MorphismProperty

lemma stableWeakEq (J : Type) [SmallCategory J] [PreservesColimitsOfShape J (grTotal c)]
    [(equivs DG.DGCat).IsStableUnderColimitsOfShape J] :
    (equivs (FilteredCat c)).IsStableUnderColimitsOfShape J := by
  have e : equivs (FilteredCat c) = (equivs DG.DGCat).inverseImage (grTotal c) := by
    ext _ _ f
    exact (weakEq_grTotal f).symm
  rw [e]
  exact stable_preserved ..

lemma cofCategory [HasCofFactorization (FilteredCat c)] [LeftProper (FilteredCat c)]
    [HasPushouts (FilteredCat c)]
    [PreservesColimitsOfShape ℕ (grTotal c)]
    (cop : ∀ I : Type, PreservesColimitsOfShape (Discrete I) (grTotal c))
    (eq : DG.trivialFib (FilteredCat c) = FilteredCat.trivialFib c) :
    CofCategory (FilteredCat c) := by
  have := stableWeakEq (c := c) ℕ
  have : IsStableUnderCoproducts.{0} (equivs (FilteredCat c)) := ⟨fun _ => stableWeakEq _⟩
  exact CellGenerators.cofCategory (by rw [eq]; exact FilteredCat.trivialFib_weakEq) (fun f _ => weakEq_of_isIso f)

instance : CofCategory (FilteredCat GradingBounds.full) := cofCategory (fun _ => inferInstance) rfl

lemma cells_gr_full : PreservesCellColimits G :=
  ⟨fun _ => inferInstance, fun _ g h => cobases_gr_full _ h g, fun _ _ => inferInstance⟩

lemma preservesHocolims_gr_full : (homotopical_grTotal GradingBounds.full).KeepsColimits :=
  Homotopical.keeps_of_cells _ preservesCof_gr_full cells_gr_full

lemma preservesHocolims_total_full : (homotopical_total GradingBounds.full).KeepsColimits :=
  Homotopical.keeps_of_preserves _ preservesCof_total_full

end FilteredCat

end

noncomputable section

open DG BigradedDG.Subquotient

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG DGCat

set_option backward.isDefEq.respectTransparency false

namespace FilteredCat

variable {c d : GradingBounds}

local notation "R" => reflect GradingBounds.full

def reflectionAdj (c : GradingBounds) : R c ⊣ incl c :=
  reflectAdj (GradingBounds.Tighter.full c)

instance : IsIso (reflectionAdj c).counit :=
  inferInstanceAs (IsIso (reflectAdj (GradingBounds.Tighter.full c)).counit)

instance : (incl c).IsRightAdjoint := (reflectionAdj c).isRightAdjoint

instance : (R c).IsLeftAdjoint := (reflectionAdj c).isLeftAdjoint

instance : (incl c).Full := inclFullyFaithful.full

instance : (incl c).Faithful := inclFullyFaithful.faithful

abbrev inclReflective (c : GradingBounds) : Reflective (incl c) where
  L := R c
  adj := reflectionAdj c

attribute [local instance] inclReflective

instance (priority := 100) : HasColimits (FilteredCat c) :=
  hasColimits_of_reflective (incl c)

lemma weakEq_incl {A B : FilteredCat c} (f : A ⟶ B) :
    WeakEq ((incl c).map f) ↔ WeakEq f := Iff.rfl

lemma homotopical_incl (c : GradingBounds) : Homotopical (incl c) :=
  fun _ _ f => (weakEq_incl f).mpr

section

variable {J : Type} [SmallCategory J]

lemma preserves_hits (F : J ⥤ FilteredCat c) {s : Cocone (F ⋙ incl c)}
    (hs : IsColimit s)
    (hits : ∀ {x y} (m : s.pt.underlying.homComplex x y), m ≠ 0 →
      ∃ (j : J) (a b : (F.obj j).Obj) (ha : (s.ι.app j).underlying.obj a = x)
        (hb : (s.ι.app j).underlying.obj b = y) (n : (F.obj j).underlying.homComplex a b),
          DGCat.on _ ha hb n = m) :
    PreservesColimit F (incl c) := by
  have fits (x y) : (s.pt.filtration x y).Fits c := by
    constructor
    · intro w hw
      refine (s.pt.filtration x y).eigenspace_bot (fun m => ?_)
      by_cases h : m = 0
      · rw [h, map_zero]
      obtain ⟨j, a, b, ha, hb, n, rfl⟩ := hits m h
      erw [(filteredMap_on (s.ι.app j) ha hb).component,
        ((F.obj j).fits a b).eq_zero_of_excluded hw ((F.obj j).filtration a b |>.component_mem w n),
        map_zero]
    · intro i e
      refine top_unique fun m _ => ?_
      by_cases h : m = 0
      · rw [h]; exact zero_mem _
      obtain ⟨j, a, b, ha, hb, n, rfl⟩ := hits m h
      exact (filteredMap_on _ ha hb).mem
        (show n ∈ ((F.obj j).filtration a b).F i by rw [((F.obj j).fits a b).cut i e]; trivial)
  let t : Cocone F := ⟨{ s.pt with fits := fits },
    ⟨fun j => s.ι.app j, fun _ _ f => s.ι.naturality f⟩⟩
  have ht : IsColimit ((incl c).mapCocone t) := hs
  exact preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects _ ht) ht

instance [IsFiltered J] : PreservesColimitsOfShape J (incl c) where
  preservesColimit {F} := by
    let s := colimit.cocone (F ⋙ incl c)
    let hs : IsColimit s := colimit.isColimit _
    refine preserves_hits F hs ?_
    intro x y m _
    obtain ⟨i, h⟩ := (s.pt.filtration x y).exhaustive m
    obtain ⟨j, a, b, n, _, e⟩ := FilteredRepresentatives.existsLift hs h
    exact ⟨j, a.obj, b.obj, a.map_eq, b.map_eq, n, e⟩

instance (I : Type) : PreservesColimitsOfShape (Discrete I) (incl c) where
  preservesColimit {F} := by
    let s := colimit.cocone (F ⋙ incl c)
    let hs : IsColimit s := colimit.isColimit _
    let h := isColimitOfPreserves (total GradingBounds.full) hs
    refine preserves_hits F hs ?_
    intro x y m hm
    obtain ⟨i, a, ha⟩ := DGCat.lift_obj h x
    obtain ⟨j, b, hb⟩ := DGCat.lift_obj h y
    by_cases e : i = j
    · subst j
      exact ⟨i, a, b, ha, hb, ((Chains.iso_iff _).mp (DGCat.coproduct_iso h i ha hb)).2 m⟩
    · exact (hm ((DGCat.coproduct_zero h i e ha hb).elim _ _)).elim

instance (priority := 100) [IsFiltered J] : PreservesColimitsOfShape J (total c) :=
  inferInstanceAs (PreservesColimitsOfShape J (incl c ⋙ total GradingBounds.full))

instance (priority := 100) (I : Type) : PreservesColimitsOfShape (Discrete I) (total c) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete I) (incl c ⋙ total GradingBounds.full))

instance (priority := 100) [IsFiltered J] : PreservesColimitsOfShape J (grTotal c) :=
  inferInstanceAs (PreservesColimitsOfShape J (incl c ⋙ grTotal GradingBounds.full))

instance (priority := 100) (I : Type) : PreservesColimitsOfShape (Discrete I) (grTotal c) :=
  inferInstanceAs (PreservesColimitsOfShape (Discrete I) (incl c ⋙ grTotal GradingBounds.full))

end

open MorphismProperty ChangeBounds

lemma trivialFib_cast (E : TruncationFamily c d) :
    FilteredCat.trivialFib c ≤ (FilteredCat.trivialFib d).inverseImage E.cast := by
  intro A B f h
  have w := E.homotopical (FilteredCat.trivialFib_weakEq _ h)
  refine ⟨h.1, fun a b n => ?_⟩
  rw [Chains.trivialFib_iff, Chains.epi_iff]
  exact ⟨E.surj_fiber f a b (fun i =>
    (Chains.epi_iff _).mp ((Chains.trivialFib_iff _).mp (h.2 a b i)).1) n, w.1 a b n⟩

lemma trivialFib_reflect :
    FilteredCat.trivialFib c ≤ (FilteredCat.trivialFib d).inverseImage (reflect c d) :=
  trivialFib_cast _

instance (priority := 100) (J : Type) [SmallCategory J] [IsFiltered J] :
    (FilteredCat.trivialFib c).IsStableUnderColimitsOfShape J :=
  stable_preserved (M := FilteredCat.trivialFib GradingBounds.full) J (incl c)

instance (priority := 100) : HasCofFactorization (FilteredCat c) where
  tf := FilteredCat.trivialFib c
  factor := CellGenerators.reflective_factor (reflectionAdj c) (FilteredCat.trivialFib c) (fun _ _ _ h => h) trivialFib_reflect

lemma unitObj_cofibrant (c : GradingBounds) : Cofibrant (unitObj c) := by
  change (FilteredCat.trivialFib c).llp _
  rw [trivialFib_eq]
  exact (cellGenerators c).point_llp

instance (priority := 100) : LeftProper (FilteredCat c) := by
  have : (equivs (FilteredCat c)).IsStableUnderRetracts := ⟨fun { _ _ _ _ f _} r w =>
    @weakEq_of_isIso _ _ _ f (of_retract (P := isomorphisms _) (r.map (localizationFunctor _)) (WeakEq.isIso w))⟩
  exact CellGenerators.reflective_clean (reflectionAdj c) trivialFib_reflect
    (homotopical_reflect _ _) (homotopical_incl c)

instance (priority := 100) : CofCategory (FilteredCat c) :=
  cofCategory (fun _ => inferInstance) rfl

lemma preservesCof_cast (h : d.Tighter c) (E : TruncationFamily c d) : PreservesCof E.cast :=
  CellGenerators.cof_adj (E.adj h) _ (fun _ _ _ w => w)

lemma preservesHocolims_cast (h : d.Tighter c) (E : TruncationFamily c d) :
    E.homotopical.KeepsColimits := by
  have := (E.adj h).isLeftAdjoint
  intro _ _ _ _ _ hf
  exact E.homotopical.keeps_of_preserves (preservesCof_cast h E) hf

lemma preservesHocolims_reflect (h : d.Tighter c) :
    (homotopical_reflect c d).KeepsColimits :=
  preservesHocolims_cast h _

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredCat

variable {c : GradingBounds}

open DG.DGCat

def memStage (A : FilteredCat c) (n : ℕ) (p : HomVector A.underlying) : Prop :=
  p.val ∈ (A.filtration p.src p.tgt).F n

def elementsAtStage (c : GradingBounds) (n : ℕ) : FilteredCat c ⥤ Type where
  obj A := {p // A.memStage n p}
  map f := ↾(fun p => ⟨homVectors.map f.underlying p.val, (f.filteredMap _ _).mem p.property⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace StageElements

variable {F : J ⥤ FilteredCat c}

instance (n : ℕ) : PreservesFiniteLimits (elementsAtStage c n) := by
  refine ⟨fun _ _ _ => ⟨fun {F} => ⟨fun {s} hs => (Types.isLimit_iff _).mpr ?_⟩⟩⟩
  intro x hx
  let h := isLimitOfPreserves homVectors (isLimitOfPreserves (total c) hs)
  obtain ⟨p, hp, u⟩ := (Types.isLimit_iff _).mp ⟨h⟩ (fun j => (x j).val)
    (fun f => congrArg Subtype.val (hx f))
  have q : s.pt.memStage n p := by
    refine (FilteredComplex.limit_mem (isHomLimit hs p.src p.tgt)).mpr fun j => ?_
    show (F.obj j).memStage n (homVectors.map (s.π.app j).underlying p)
    exact hp j ▸ (x j).property
  exact ⟨⟨p, q⟩, fun j => Subtype.ext (hp j), fun y hy =>
    Subtype.ext (u y.val fun j => congrArg Subtype.val (hy j))⟩

def limitOfElementsAtStage [FinCategory J] {s : Cone F}
    (ht : IsLimit ((total c).mapCone s))
    (hl : ∀ n, IsLimit ((elementsAtStage c n).mapCone s)) : IsLimit s := by
  refine limitOfHomLimits _ (isLimitOfPreserves DGCat.objs ht) (fun a b =>
    FilteredComplex.ofTotal (fiberLimit ht (coneObjSection s a) (coneObjSection s b)
      (a := a) (b := b) (fun _ => rfl) (fun _ => rfl)) ?_)
  intro n x hx
  let p : HomVector s.pt.underlying := ⟨a, b, x⟩
  let t := homVectors.mapCone ((total c).mapCone s)
  obtain ⟨z, hz, _⟩ := (Types.isLimit_iff _).mp ⟨hl n⟩
    (fun j => ⟨t.π.app j p, hx j⟩)
    (fun f => Subtype.ext (by exact ConcreteCategory.congr_hom (t.w f) p))
  have e : z.val = p := by
    obtain ⟨_, _, u⟩ := (Types.isLimit_iff _).mp ⟨isLimitOfPreserves homVectors ht⟩
      (fun j => t.π.app j p) (fun f => ConcreteCategory.congr_hom (t.w f) p)
    exact (u _ fun j => congrArg Subtype.val (hz j)).trans (u p (fun _ => rfl)).symm
  exact show s.pt.memStage n p from e ▸ z.property

variable [IsFiltered J]

instance (n : ℕ) : PreservesColimitsOfShape J (elementsAtStage c n) := by
  refine ⟨fun {F} => ⟨fun {s} hs => ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩⟩⟩
  · rintro ⟨⟨a, b, v⟩, hv⟩
    obtain ⟨j, x, y, w, hw, e⟩ := FilteredRepresentatives.existsLift (c := (incl c).mapCocone s)
      (a := a) (b := b) (isColimitOfPreserves (incl c) hs)
      (u := v) (n := n) hv
    exact ⟨j, ⟨⟨x.obj, y.obj, w⟩, hw⟩, Subtype.ext
      (((HomVector.iff_map (s.ι.app j).underlying x.map_eq y.map_eq w v).mpr e).symm)⟩
  · intro i x y e
    let h := isColimitOfPreserves homVectors (isColimitOfPreserves (total c) hs)
    obtain ⟨j, f, t⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      h (i := i) x.val y.val).mp (congrArg Subtype.val e)
    exact ⟨j, f, Subtype.ext t⟩

instance : PreservesFiniteLimits (colim : (J ⥤ FilteredCat c) ⥤ FilteredCat c) := by
  refine ⟨fun I _ _ => ?_⟩
  let F : (J ⥤ FilteredCat c) ⥤ FilteredCat c := colim
  have : PreservesLimitsOfShape I (F ⋙ total c) :=
    preservesLimitsOfShape_of_natIso (preservesColimitNatIso _).symm
  have key (n) : PreservesLimitsOfShape I (F ⋙ elementsAtStage c n) :=
    preservesLimitsOfShape_of_natIso (preservesColimitNatIso _).symm
  exact ⟨fun {_} => ⟨fun {_} h => ⟨limitOfElementsAtStage
    (isLimitOfPreserves (F ⋙ total c) h)
    (fun n => isLimitOfPreserves (F ⋙ elementsAtStage c n) h)⟩⟩⟩

end StageElements
end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

open MonoidalCategory

namespace FilteredCat

namespace LiftingTest

def objectPairs : LaxLabels (FilteredCat GradingBounds.full) where
  obj A := A.Obj × A.Obj
  map f x := (f.underlying.obj x.1, f.underlying.obj x.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  unit := ((), ())
  pair x y := ((x.1, y.1), (x.2, y.2))
  map_tensor _ _ _ _ := rfl
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl
  flip _ _ := rfl

theorem objectPairs_strong : objectPairs.Strong where
  unit _ := rfl
  pair _ _ := (Equiv.prodProdProdComm ..).bijective

private abbrev first {X Y : objectPairs.Total} (f : X ⟶ Y) :
    f.base.underlying.obj X.label.1 = Y.label.1 := congrArg Prod.fst f.comm

private abbrev second {X Y : objectPairs.Total} (f : X ⟶ Y) :
    f.base.underlying.obj X.label.2 = Y.label.2 := congrArg Prod.snd f.comm

/-- Fiber of morphisms. -/
def homFunctor : objectPairs.Total ⥤ FilteredComplex where
  obj X := X.base.filteredComplex X.label.1 X.label.2
  map f := homMap f.base (first f) (second f)
  map_id _ := rfl
  map_comp _ _ := (homMap_comp ..).symm

theorem homFunctor_tensor {X Y U V : objectPairs.Total} (f : X ⟶ Y) (g : U ⟶ V) :
    homFunctor.map (f ⊗ₘ g) = homFunctor.map f ⊗ₘ homFunctor.map g :=
  FilteredComplex.hom_ext (DGCat.on_tensor _ _ (first f) (second f) (first g) (second g))

instance : homFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := .refl _
    μIso := fun _ _ => .refl _
    μIso_hom_natural_left := fun f Z => (homFunctor_tensor f (𝟙 Z)).symm
    μIso_hom_natural_right := fun Z f => (homFunctor_tensor (𝟙 Z) f).symm
    associativity := fun X Y Z =>
      Functor.LaxMonoidal.associativity (𝟭 FilteredComplex)
        (homFunctor.obj X) (homFunctor.obj Y) (homFunctor.obj Z)
    left_unitality := fun X =>
      Functor.LaxMonoidal.left_unitality (𝟭 FilteredComplex) (homFunctor.obj X)
    right_unitality := fun X =>
      Functor.LaxMonoidal.right_unitality (𝟭 FilteredComplex) (homFunctor.obj X)
  }

instance : homFunctor.Braided where
  braided _ _ := rfl

theorem homFunctor_reads : LaxLabels.DetectsLimits homFunctor := by
  intro J _ K c hc
  let x : ObjSection (K ⋙ objectPairs.forget) := ⟨fun j => (K.obj j).label.1, fun g => first (K.map g)⟩
  let y : ObjSection (K ⋙ objectPairs.forget) :=
    ⟨fun j => (K.obj j).label.2, fun g => second (K.map g)⟩
  exact ⟨(isHomLimit hc).any x y (a := c.pt.label.1) (b := c.pt.label.2)
    (fun j => first (c.π.app j)) (fun j => second (c.π.app j))⟩

attribute [local instance] DGCat.objsMonoidal DGCat.objsBraided

theorem full : MatchingAcyclicity (FilteredCat GradingBounds.full) := by
  rw [matchingAcyclicity_iff_detectsTrivialFib]
  intro I _ R S f h
  constructor
  · exact (epi_iff_surjective ((objs _).map (f.app Set.univ))).mp
      (epi_of_matchingEpi.transfer (objs _) f (fun s =>
        (epi_iff_surjective _).mpr (h s).1))
  intro a b
  exact objectPairs_strong.transfer homFunctor homFunctor_reads FilteredComplex.detectsFromMatching
    f
    (fun s x => (h s).2 x.1 x.2) (a, b)

end LiftingTest

instance (c : GradingBounds) : MatchingAcyclicity (FilteredCat c) := by
  have := LiftingTest.full
  exact MatchingAcyclicity.reflect (reflectAdj (GradingBounds.Tighter.full c)) trivialFib_reflect
    (fun _ _ _ => id)

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

namespace FilteredCat.HomFibrations

open MorphismProperty

attribute [local instance] SubsetDiagram.trivialFib_base SubsetDiagram.trivialFib_mul

def homTrivialFib (c : GradingBounds) : MorphismProperty (FilteredCat c) :=
  fun _ _ f => ∀ a b n, DG.trivialFib Cochain ((f.filteredMap a b).stage n)

variable {c d : GradingBounds} {A B : FilteredCat c}

lemma homTrivialFib_iso (f : A ⟶ B) [IsIso f] : homTrivialFib c f := fun a b n =>
  (DG.trivialFib Cochain).of_isIso ((FilteredComplex.stage n).map
    (homMap f (a := a) (b := b) rfl rfl))

instance : (homTrivialFib c).IsMultiplicative where
  id_mem _ := homTrivialFib_iso _
  comp_mem f _ hf hg a b n :=
    (DG.trivialFib Cochain).comp_mem _ _ (hf a b n) (hg (f.underlying.obj a) (f.underlying.obj b) n)

instance : (homTrivialFib c).IsStableUnderBaseChange where
  of_isPullback := by
    intro _ _ _ _ _ g e _ sq hg a b n
    have h := IsPullback.of_isLimit_cone
      (isLimitOfPreserves (FilteredComplex.stage n) (isHomLimit sq.isLimit a b))
    exact of_isPullback (P := DG.trivialFib Cochain) h (hg (e.underlying.obj a)
        (e.underlying.obj b) n)

lemma homTrivialFib_cast (E : ChangeBounds.TruncationFamily c d) :
    homTrivialFib c ≤ (homTrivialFib d).inverseImage E.cast := by
  intro A B f h a b n
  rw [Chains.trivialFib_iff, Chains.epi_iff]
  have k := fun i => (Chains.trivialFib_iff _).mp (h a b i)
  exact ⟨E.surj_fiber f a b (fun i => (Chains.epi_iff _).mp (k i).1) n,
    E.weakEq_fiber f a b (fun i => (k i).2) n⟩

lemma homTrivialFib_reflect : homTrivialFib c ≤ (homTrivialFib d).inverseImage (reflect c d) :=
  homTrivialFib_cast _

lemma detectsFromMatching_full : DetectsFromMatching (homTrivialFib GradingBounds.full) := by
  intro I _ _ _ f h a b
  exact LiftingTest.objectPairs_strong.transfer LiftingTest.homFunctor LiftingTest.homFunctor_reads
    FilteredComplex.detectsFromMatching f
    (fun s x => h s x.1 x.2) (a, b)

lemma detectsFromMatching (c : GradingBounds) : DetectsFromMatching (homTrivialFib c) := by
  intro I _ Y Y' j h
  let ad := reflectAdj (GradingBounds.Tighter.full c)
  obtain ⟨X, e, he⟩ := SubsetDiagram.exists_matchingPullback ad Y
  obtain ⟨X', e', he'⟩ := SubsetDiagram.exists_matchingPullback ad Y'
  obtain ⟨i, w⟩ := he'.factor (e ≫ j)
  have hi : homTrivialFib GradingBounds.full (i.app Set.univ) := by
    refine detectsFromMatching_full i fun y => ?_
    rcases Set.eq_empty_or_nonempty y with rfl | hy
    · have := i.empty_relMatching_iso
      exact homTrivialFib_iso _
    obtain ⟨_, p⟩ := he.relMatching he' i j w y hy
    exact of_isPullback p (h y)
  have := he.iso_app Set.univ
  have := he'.iso_app Set.univ
  have eq : (reflect GradingBounds.full c).map (i.app Set.univ) ≫ e'.app Set.univ =
      e.app Set.univ ≫ j.app Set.univ :=
    congrArg (fun f => f.app Set.univ) w
  rw [← (homTrivialFib c).cancel_left_of_respectsIso (e.app Set.univ), ← eq,
    (homTrivialFib c).cancel_right_of_respectsIso]
  exact homTrivialFib_reflect _ hi

lemma root_split {I : Type} [Finite I] (R : SubsetDiagram I (FilteredCat c))
    (h : ∀ x : Set I, x.Nontrivial → homTrivialFib c (R.toMatching x))
    {a b} (p : ProperSplit Set.univ a b) : homTrivialFib c (R.split p) := by
  obtain ⟨s, ha, hb⟩ := p.toDisjointUnion.exists_inter
  subst a; subst b
  rw [← R.decompose_parts p]
  refine detectsFromMatching c (R.separate s) fun x => ?_
  by_cases hp : x ∩ s = ∅ ∨ x ∩ sᶜ = ∅
  · have := R.separate_pure_relMatching s hp
    exact homTrivialFib_iso _
  rw [not_or, ← Ne.eq_def, ← Ne.eq_def,
    ← Set.nonempty_iff_ne_empty, ← Set.nonempty_iff_ne_empty] at hp
  have q : ProperSplit x (x ∩ s) (x ∩ sᶜ) := ⟨splitByInter s x, hp.1, hp.2⟩
  have := R.pair_toMatching_iso s q
  rw [← (homTrivialFib c).cancel_right_of_respectsIso _
    (pullback.fst _ _), SubsetDiagram.Hom.relMatching_fst]
  exact h x q.nontrivial

end FilteredCat.HomFibrations

end

end OAI.CategoryTheory.FilteredDG
