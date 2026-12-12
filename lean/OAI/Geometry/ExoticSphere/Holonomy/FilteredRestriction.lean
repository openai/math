import OAI.CategoryTheory.FilteredDG.ComparisonDiagram
import OAI.CategoryTheory.FilteredDG.HomotopyColimits
import OAI.Geometry.ExoticSphere.Holonomy.RestrictionIsomorphisms

/-!
Isomorphisms on restriction coordinate the levels and transition maps of filtered comparisons.
-/

/-! Ribbon compatibility, detection, and extension. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG
  OAI.CategoryTheory.FilteredDG.FilteredCat

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  [HasProjections I] [HasProjections J]
  {u : I ⥤ J} (p : PreservesCuts u)

structure FilteredRestriction (R : ComparisonDiagram I) (S : ComparisonDiagram J) where
  one : RestrictionIso p R.first S.first
  two : RestrictionIso p R.second S.second
  joint : (one.post homotopical_firstGr).Commutes (two.post (homotopical_collapse .gradedFiltered) :) R.firstComparison S.firstComparison

variable {p}

lemma RestrictionIso.commutes_app
    {C : Type*} [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
    {D : Type*} [Category* D] [Relative D] [MonoidalCategory D] [SymmetricCategory D]
    {E : Type*} [Category* E] [Relative E] [MonoidalCategory E] [SymmetricCategory E]
    {F : C ⥤ D} [F.Braided] {G : C ⥤ E} [G.Braided] {H : E ⥤ D} [H.Braided]
    {X : SplitDiagram I C} {Y : SplitDiagram J C}
    (r : RestrictionIso p X Y)
    (d : Homotopical F) (e : Homotopical G) (k : Homotopical H)
    (τ : F ⟶ G ⋙ H)
    (a : ∀ Z : SplitDiagram I C, postObj F Z ⟶ postObj H (postObj G Z))
    (ha : ∀ Z x, (a Z).app x = τ.app (Z.obj x))
    (b : postObj F Y ⟶ postObj H (postObj G Y))
    (hb : ∀ y, b.app y = τ.app (Y.obj y)) :
    (r.post d).Commutes ((r.post e).post k) (ho (a X)) (ho b) := by
  rw [Commutes, PreservesCuts.derivedPull_ho]
  have h := d.hoPostSplit.natural (e.hoPostSplit.trans k.hoPostSplit) (fun Z => ho (a Z)) (by
    intro U V g
    simp only [HoAction.trans_apply, Homotopical.hoPostSplit_ho, ← ho_comp]
    refine congrArg ho (SplitDiagram.Hom.ext (funext fun x => ?_))
    change F.map (g.app x) ≫ (a V).app x = (a U).app x ≫ _
    rw [ha, ha]
    exact τ.naturality _) r.arrow
  have key : (p.pull D).map b = a (p.pullObj Y) :=
    SplitDiagram.Hom.ext (funext fun x => (hb _).trans (ha (p.pullObj Y) x).symm)
  rw [key]
  exact h.symm

namespace FilteredRestriction

variable {R : ComparisonDiagram I} {S : ComparisonDiagram J} (s : FilteredRestriction p R S)

def bigradedDiagram : RestrictionIso p R.secondGraded S.secondGraded :=
  s.two.post homotopical_secondGr

def start : RestrictionIso p R.weightZeroDiagram S.weightZeroDiagram :=
  s.bigradedDiagram.post (homotopical_weightZero _)

def totalComparison : RestrictionIso p R.totalDiagram S.totalDiagram :=
  s.one.post (homotopical_total _)

attribute [local instance] leadZero_isMonoidal zeroToCollapse_isMonoidal zeroIncl_isMonoidal

lemma cost1 : (s.one.post (homotopical_zeroPiece _)).Commutes
    ((s.one.post homotopical_firstGr).post (homotopical_weightZero _)) R.firstLead S.firstLead :=
  s.one.commutes_app _ _ _ (leadZero IndexedFiltered.firstShift)
    (leadMap _) (fun _ _ => rfl) (leadMap _ _) (fun _ => rfl)

lemma cost2 : (s.two.post (homotopical_zeroPiece _)).Commutes
    s.start R.secondLead S.secondLead :=
  s.two.commutes_app _ _ _ (leadZero IndexedFiltered.secondShift)
    (leadMap _) (fun _ _ => rfl) (leadMap _ _) (fun _ => rfl)

lemma heightDecomposition : s.start.Commutes (s.one.post (homotopical_zeroPiece _))
    R.toFirstZeroPiece S.toFirstZeroPiece :=
  s.cost2.inv.comp ((s.two.commutes_app (homotopical_zeroPiece _)
        (homotopical_collapse .gradedFiltered)
    (homotopical_weightZero _) (zeroToCollapse .gradedFiltered) collapseMap (fun _ _ => rfl) (collapseMap _) (fun _ => rfl)).comp
    ((RestrictionIso.Commutes.post (homotopical_weightZero .graded) s.joint).inv.comp s.cost1.inv))

lemma compare : s.start.Commutes s.totalComparison R.compare S.compare :=
  s.heightDecomposition.comp (s.one.commutes_postNat (zeroIncl _) _ _)

end FilteredRestriction

section
open OAI.CategoryTheory.DG.PrismAction Limits

theorem ExtendedFromDisk.reflect
    {C : Type*} [Category* C] [Relative C] [HasCofFactorization C] [CofCategory C]
    [HasColimitsOfSize.{0, 0} C]
    {D : Type*} [Category* D] [Relative D] [ExtendsLeft D] [PointwiseConservative D] [Finality D]
      [Saturated D]
    {F : C ⥤ D} {d : Homotopical F}
    (k : d.KeepsColimits) (q : ∀ {x y} (f : x ⟶ y), WeakEq (F.map f) → WeakEq f)
    {A : Atlas} {X : ActiveCat (AtlasContexts A.withDisk) ⥤ C}
    (h : ExtendedFromDisk A (X ⋙ F)) :
    ExtendedFromDisk A X := by
  have here : (contextEnvironment A.withDisk).IsLocal X := fun j p => q _ (h.prism_local j p)
  obtain ⟨U, t, ht⟩ :=
    (contextEnvironment A.withDisk).reflectedLan_exists (DiskInclusion A) (DiskInclusion A ⋙ X)
  obtain ⟨g, e⟩ := ht.exists_desc here (𝟙 _)
  have : IsIso (d.post g) := by
    apply ((ht.whisker k).post_iff (real_contextEnvironment _) _).mp
    simp only [d.res_post, ← HoAction.comp, e, HoAction.id]
    exact h
  have : IsIso g := by
    refine PointwiseConservative.pointwise _ fun i =>
      cofibrationAxioms.reflect (fun _ : Unit => d.lift) ?_ _ ?_
    · intro x y f hf
      exact q f (Saturated.sat _ (by rw [← d.map_ho]; exact hf ()))
    · intro _
      change IsIso (d.map _)
      rw [← d.hoEval_post]
      infer_instance
  unfold ExtendedFromDisk
  rw [← e]
  exact ht.post _

end

section
open OAI.CategoryTheory.DG.PrismAction

structure StableSegal {C : Type*} [Category* C] [Relative C] [MonoidalCategory C]
    [SymmetricCategory C]
    {A : Atlas} (X : SplitDiagram (AtlasContexts A) C) : Prop where
  segal : X.Segal
  satisfiesLocalCondition : (contextEnvironment A).IsLocal X.activeCat

variable {C : Type*} [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
    {D : Type*} [Category* D] [Relative D] [MonoidalCategory D] [SymmetricCategory D]
    {A : Atlas} {X Y : SplitDiagram (AtlasContexts A) C}

lemma StableSegal.post {F : C ⥤ D} [F.Braided]
    (h : StableSegal X) (d : Homotopical F) : StableSegal (postObj F X) :=
  ⟨h.segal.post d, fun _ _ => d (h.satisfiesLocalCondition _ _)⟩

lemma StableSegal.reflect {F : C ⥤ D} [F.Braided]
    (h : StableSegal (postObj F X))
    (q : ∀ {x y} (f : x ⟶ y), WeakEq (F.map f) → WeakEq f) : StableSegal X where
  segal := by
    intro _ _ _ _ _ c
    apply q
    exact (WeakEq.left (WeakEq.iso (Functor.OplaxMonoidal.δ F _ _))).mp (h.segal c)
  satisfiesLocalCondition j p := q _ (h.satisfiesLocalCondition _ _)

lemma stableSegal_iso [RelativeTensor C] [HasCofFactorization C] [CofCategory C]
    (f : DerivedHom X Y) [IsIso f] :
    StableSegal X ↔ StableSegal Y :=
  let s := segal_congr f
  let h := (contextEnvironment _).isLocal_iso_iff (derivedForget f)
  ⟨fun k => ⟨s.mp k.segal, h.mp k.satisfiesLocalCondition⟩,
    fun k => ⟨s.mpr k.segal, h.mpr k.satisfiesLocalCondition⟩⟩

lemma RestrictionIso.stableSegal [RelativeTensor C] [HasCofFactorization C] [CofCategory C]
    {B : Atlas} {u : AtlasContexts A ⥤ AtlasContexts B} {p : PreservesCuts u}
      {Y : SplitDiagram (AtlasContexts B) C}
    (r : RestrictionIso p X Y)
    (k : (contextEnvironment A).Commutes (contextEnvironment B) p.activeCat)
    (h : StableSegal Y) :
    StableSegal X :=
  (stableSegal_iso r.arrow).mp ⟨h.segal.pull _, h.satisfiesLocalCondition.res k⟩

end

variable {A : Atlas}

lemma stableSegal_factors
    (R : ComparisonDiagram (AtlasContexts A)) (h : StableSegal R.secondGraded) :
    StableSegal R.first ∧ StableSegal R.second :=
  have h2 := h.reflect fun f => (weakEq_grading _ f).mp
  ⟨((stableSegal_iso R.firstComparison).mpr (h2.post (homotopical_collapse _) :)).reflect
    (fun f => (weakEq_grading _ f).mp), h2⟩

lemma stableSegal_comparison
    {C Y : SplitDiagram (AtlasContexts A) DGCat} {T : SplitDiagram (AtlasContexts A)
        (FilteredCat .bigraded)}
    {w : DerivedHom C Y} {rise : DerivedHom C (postObj (weightZero _) T)}
    (c : ComparisonFactorization w rise) (t : StableSegal T) :
    StableSegal c.first ∧ StableSegal c.second :=
  stableSegal_factors _ ((stableSegal_iso c.gradedMap).mp t)

lemma extendedFromDisk_of_total [Finality DGCat]
    {T : SplitDiagram (AtlasContexts A.withDisk) (FilteredCat .bigraded)}
    (p : ExtendedFromDisk A (postObj (FilteredCat.total _) T).activeCat) :
      ExtendedFromDisk A T.activeCat :=
  ExtendedFromDisk.reflect (preservesHocolims_total .bigraded)
    (fun f => (weakEq_trivialFiltration (trivialFiltration_cut _ rfl) (trivialFiltration_cut _ rfl)
          f).mpr) p

class IntegrationHypotheses : Prop where
  body : AdmitsExtension DGCat
  city_stable : ∀ c, AdmitsExtension (FilteredCat c)
  body_final : Finality DGCat
  day_final : ∀ c, Finality (FilteredCat c)

end Holonomy

end

end OAI.Geometry.ExoticSphere
