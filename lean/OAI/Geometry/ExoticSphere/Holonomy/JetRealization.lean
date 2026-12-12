import OAI.CategoryTheory.DG.DerivedBimodule.Refinement
import OAI.CategoryTheory.FilteredDG.MarkedObjects
import OAI.Geometry.ExoticSphere.Holonomy.ClassicalComparison
import OAI.Geometry.ExoticSphere.Holonomy.GradedRealization
import OAI.Geometry.ExoticSphere.Holonomy.OrderZeroCoordinates
import OAI.Geometry.ExoticSphere.Jet.MarkedRealization

/-!
Combine the filtered surface maps with their meridian identifications to obtain the integrated
comparison of jet and geometric vacua.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra FilteredCharts
  OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Graded
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 90000

variable {S : PhasePair} (R : S.Reflection) {L : JetBounds.CurrentCharacterization}
  {b : CylinderOps}
    {D : ∀ h, AnnularModelAt R.diskAction b models h}
    {dye : CoefficientModule GL2Jet.dilationGroup}

structure JetComparison (tree : JetBounds.JetRealization L ⟨models, D⟩)
    (r : HolonomyReader (D .lifted)) (t : torus.Decomposable) (e : dye.SystemWithExcision) where
  annulusFiltration : JetBounds.IntegrationFiltration tree models.annulusInTorus
  realization : Realization R.diskAction
  torusIdentification : realization.TorusIdentification t annulusFiltration.compareVacuum
  reads_holonomy : realization.ReadsVacuum r
  edge_agreement : torusIdentification.ShiftedComparison e (fun i j => (annulusFiltration.filtration.layer i j).zeroMark)
  gradedRealization {A : Atlas} (s : A.Decomposable) : realization.GradedRealization e s.withDisk

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG
  OAI.CategoryTheory.FilteredDG.FilteredCat Skein.EnhancedSewing Skein.SpatialAlgebra
  OAI.CategoryTheory.GroupoidCoefficients
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 90000

section
variable {J : Type} [SmallCategory J] [HasProjections J]
    {C₀ C Y₀ Y : SplitDiagram J DGCat}
    {T₀ T : SplitDiagram J (FilteredCat .bigraded)}

def transferComparison
    {w₀ : DerivedHom C₀ Y₀} {rise₀ : DerivedHom C₀ (postObj (weightZero _) T₀)}
    (d : ComparisonFactorization w₀ rise₀)
    (c : DerivedHom C C₀)
    (y : DerivedHom Y₀ Y) [IsIso y] (t : DerivedHom T T₀) [IsIso t]
    (rise : DerivedHom C (postObj (weightZero _) T))
    (h : rise ≫ (homotopical_weightZero _).hoPostSplit t = c ≫ rise₀) :
    ComparisonFactorization (c ≫ w₀ ≫ y) rise := by
  refine  { toComparisonDiagram := d.toComparisonDiagram
            gradedMap := t ≫ d.gradedMap
            totalMap := d.totalMap ≫ y
            factors := ?_ }
  rw [HoAction.comp, assoc, ← assoc rise, h, assoc]
  conv => rhs; rw [← d.factors]
  simp only [assoc]

lemma crownDK_ff [HasInitialNullary J] (x : Pointing C) (y : Pointing Y)
    (f : C ⟶ Y) (h : ∀ j, DGCat.QuasiFullyFaithful (f.app j)) :
    IsIso (x.derivedEnd y (ho f)) := by
  rw [Pointing.derivedEnd_ho]
  have w : WeakEq (x.endAlgebraMap y f) :=
    fun j => CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg_we (f := (x.map y f).app j) (h j)
  exact w.isIso

end

namespace JetRealization
section
attribute [local instance] IntegrationHypotheses.city_stable IntegrationHypotheses.day_final
  IntegrationHypotheses.body IntegrationHypotheses.body_final

structure FilteredExtension {A : Atlas} (k : A.Key) (R : FilteredCat.ComparisonDiagram
      (AtlasContexts diskAtlas)) where
  gradedDiagram : FilteredCat.ComparisonDiagram (AtlasContexts A.withDisk)
  filteredRestriction : FilteredRestriction (includeDisk A k) R gradedDiagram
  firstStable : ExtendedFromDisk A gradedDiagram.first.activeCat
  secondStable : ExtendedFromDisk A gradedDiagram.second.activeCat

def filteredExtension [IntegrationHypotheses] (A : Atlas) (k : A.Key)
    (R : FilteredCat.ComparisonDiagram (AtlasContexts diskAtlas))
    (h : StableSegal R.secondGraded) : FilteredExtension k R := by
  have h := stableSegal_factors R h
  let r := extendFromDiskRestrictionIso A k h.1.satisfiesLocalCondition
  let s := extendFromDiskRestrictionIso A k h.2.satisfiesLocalCondition
  have x := extension_extendedFromDisk A k h.1.satisfiesLocalCondition
  have y := extension_extendedFromDisk A k h.2.satisfiesLocalCondition
  have f : ExtendedFromDisk A (postObj firstGr (extendFromDisk A k R.first)).activeCat :=
    x.send preservesHocolims_firstGr
  have g :
      ExtendedFromDisk A (postObj (FilteredCat.collapse _)
          (extendFromDisk A k R.second)).activeCat :=
    y.send (preservesHocolims_collapse _)
  exact ⟨{ first := extendFromDisk A k R.first
           second := extendFromDisk A k R.second
           firstComparison := (r.post homotopical_firstGr).liftMap (s.post (homotopical_collapse _) :) f g R.firstComparison },
        ⟨r, s, RestrictionIso.commutes_liftMap _ _ f g _⟩, x, y⟩

variable {A : Atlas}

def extendedFactorization [IntegrationHypotheses]
    {C₀ Y₀ : SplitDiagram (AtlasContexts diskAtlas) DGCat} {C Y : SplitDiagram
        (AtlasContexts A.withDisk) DGCat}
    {T₀ : SplitDiagram (AtlasContexts diskAtlas) (FilteredCat .bigraded)}
      {T : SplitDiagram (AtlasContexts A.withDisk) (FilteredCat .bigraded)}
    {w₀ : DerivedHom C₀ Y₀} {w : DerivedHom C Y}
    {rise₀ : DerivedHom C₀ (postObj (weightZero _) T₀)}
    {rise : DerivedHom C (postObj (weightZero _) T)}
    (d : ComparisonFactorization w₀ rise₀)
    {k : A.Key}
    {a : RestrictionIso (includeDisk A k) C₀ C} {b : RestrictionIso (includeDisk A k) Y₀ Y}
    {t : RestrictionIso (includeDisk A k) T₀ T}
    (hw : a.Commutes b w₀ w)
    (hr : a.Commutes (t.post (homotopical_weightZero _)) rise₀ rise)
    (p : StableSegal T₀)
    (x : ExtendedFromDisk A C.activeCat) (y : ExtendedFromDisk A Y.activeCat)
      (z : ExtendedFromDisk A T.activeCat) :
    ComparisonFactorization w rise := by
  let l := filteredExtension A k d.toComparisonDiagram ((stableSegal_iso d.gradedMap).mp p)
  let S := l.gradedDiagram
  let s := l.filteredRestriction
  have F : ExtendedFromDisk A S.totalDiagram.activeCat :=
    l.firstStable.send (preservesHocolims_total _)
  have ST : ExtendedFromDisk A S.secondGraded.activeCat :=
    l.secondStable.send preservesHocolims_secondGr
  refine  { toComparisonDiagram := S
            totalMap := s.totalComparison.liftMap b F y d.totalMap
            gradedMap := t.liftMap s.bigradedDiagram z ST d.gradedMap
            factors := RestrictionIso.Commutes.same ?_ hw x y }
  rw (occs := .pos [1]) [← d.factors]
  exact hr.comp (((t.commutes_liftMap s.bigradedDiagram z ST d.gradedMap).post _).comp
    (s.compare.comp (s.totalComparison.commutes_liftMap b F y d.totalMap)))

variable {Z C Y : SplitDiagram (AtlasContexts A) DGCat}
    {T : SplitDiagram (AtlasContexts A) (FilteredCat .bigraded)} {z : Pointing Z}

def wovenGradedLift {w : DerivedHom C Y} {rise : DerivedHom C (postObj (weightZero _) T)}
    (k : ComparisonFactorization w rise)
    (c : Pointing C) (t : Pointing T)
    (p : StableSegal T) (wt : ∀ x, IndexedFiltered.VerticallyAcyclic (t.pointedFiltered.obj x))
    (y : Pointing Y) (d : DerivedHom Y Z)
    (i : IsIso (y.derivedEnd z d)) :
    Holonomy.GradedLift z t (c.derivedEnd z (w ≫ d)) (gradedRestriction c t rise) := by
  refine  { toComparisonDiagram := k.toComparisonDiagram
            first_stable := (stableSegal_comparison k p).1
            second_stable := (stableSegal_comparison k p).2
            balmy := fun x =>
              (IndexedFiltered.verticallyAcyclic_iff (asIso (derivedEval x (t.pointedFilteredLift k.secondGrPointing k.gradedMap)))).mp (wt x)
            realize := k.totalMap ≫ d
            iso := by rw [k.totalPointing.derivedEnd_comp y]; infer_instance
            gradedPointingMap := t.pointedFilteredLift k.secondGrPointing k.gradedMap
            comparison_eq := ?_ }
  change _ ≫ _ ≫ k.endComparison ≫ k.totalPointing.derivedEnd z (k.totalMap ≫ d) = _
  rw [FilteredCat.ComparisonDiagram.endComparison, gradedRestriction, assoc, assoc,
      markedEndComparison_natural_assoc,
    IsIso.inv_hom_id_assoc,
    ← Pointing.derivedEnd_comp, ← Pointing.derivedEnd_comp, ← Pointing.derivedEnd_comp]
  rw [← assoc k.compare, ← assoc _ _ d, ← assoc _ _ d, k.factors]

end

variable {S : PhasePair} {A : Atlas} (s : A.Decomposable)
    {T : SplitDiagram (AtlasContexts A.withDisk) (FilteredCat .bigraded)}

abbrev jetLabels : Pointing (jetPaths s.withDisk) :=
  jetPathsFingertip.pull (atlasInclusion s.withDisk)

abbrev cylinderLabels (S : PhasePair) := (cylinderDiagram.roots S .lifted).pull (atlasInclusion s.withDisk)

def endMap (g : Holonomy.JetRealization S) :
    DerivedHom (jetLabels s).endAlgebra (cylinderLabels s S).endAlgebra :=
  (jetLabels s).derivedEnd (cylinderLabels s S) (g.comparison.map s)

lemma endMap_stitch (g : Holonomy.JetRealization S) (i : A.withDisk.Label) :
    derivedEval (AtlasContexts.singleContext A.withDisk i) (endMap s g) = g.mapEnd (s.withDisk i) :=
  g.charge_eq_widthMap s i

abbrev GradedLift (g : Holonomy.JetRealization S) (t : Pointing T)
    (rise : DerivedHom (jetPaths s.withDisk) (postObj (weightZero _) T)) :=
  Holonomy.GradedLift (cylinderLabels s S) t (endMap s g) (gradedRestriction (jetLabels s) t rise)

variable {Y : SplitDiagram SurfaceContexts DGCat}
  (inc : Y ⟶ cylinderDiagram S .lifted)
  (l : AtlasComparison SurfaceContexts.jetPaths Y) (key : ReflectionSign)
  (follow : ∀ s' : annulusAtlas.Decomposable, ReflectionEquivariant
      (jetReflection annularReflections.withDisk s'.withDisk key)
    (restrictedAction annularReflections.withDisk s'.withDisk Y) (l.map s'))

attribute [local instance] IntegrationHypotheses.city_stable IntegrationHypotheses.day_final
  IntegrationHypotheses.body IntegrationHypotheses.body_final

def gradedLift [IntegrationHypotheses] {T₀ Tf : SplitDiagram (AtlasContexts diskAtlas)
      (FilteredCat .bigraded)}
    {w₀ : DerivedHom (jetSlots diskAtlas) (underlyingDiagram Y)} {rise₀ :
        DerivedHom (jetSlots diskAtlas) (postObj (weightZero _) T₀)}
    (c : ComparisonFactorization w₀ rise₀)
    {k : A.Key} {b : RestrictionIso (includeDisk A k) Tf T}
    (pose : DerivedHom Tf T₀) [IsIso pose]
    {rise₁ : DerivedHom (jetPaths diskAtlas_decomposable) (postObj (weightZero _) Tf)}
    (h : rise₁ ≫ (homotopical_weightZero _).hoPostSplit pose = (jetCospan diskAtlas_decomposable).send ≫
        rise₀)
    {rise : DerivedHom (jetPaths s.withDisk) (postObj (weightZero _) T)}
    (hr : (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes
        (b.post (homotopical_weightZero _)) rise₁ rise)
    (hw : (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes
        (restrictToAtlasIncludeDisk s k Y)
      ((jetCospan diskAtlas_decomposable).send ≫ w₀ ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable Y)) (l.map s))
    (x : ExtendedFromDisk A (jetPaths s.withDisk).activeCat) (y : ExtendedFromDisk A
        (restrictToAtlas s.withDisk Y).activeCat)
    (z : ExtendedFromDisk A (postObj (FilteredCat.total _) T).activeCat)
    (ff : ∀ a, DGCat.QuasiFullyFaithful (inc.app a))
    (seg : T.Segal) (t : Pointing T)
    (wt : ∀ a, IndexedFiltered.VerticallyAcyclic (t.pointedFiltered.obj a)) :
    JetRealization.GradedLift s (ofComparison inc l key follow) t rise := by
  have z := extendedFromDisk_of_total z
  have p : StableSegal T := ⟨seg, z.prism_local⟩
  have := includeDirectLine_iso diskReflections diskAtlas_decomposable Y
  have := (WeakEq.iso (includeDirectLine diskReflections diskAtlas_decomposable Y)).isIso
  let cs := transferComparison c (jetCospan diskAtlas_decomposable).send
    (ho (includeDirectLine diskReflections diskAtlas_decomposable Y)) pose rise₁ h
  let cs' := extendedFactorization cs hw hr (b.stableSegal (includeDisk_commutes A k) p) x y z
  exact wovenGradedLift cs' (jetLabels s) t p wt (restrictToAtlas s.withDisk Y).pointing
    (ho ((atlasRestriction s.withDisk).map inc)) (crownDK_ff _ _ _ (fun _ => ff _))

end JetRealization
end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! The filtration at a sphere and its compatibility with `ClassicalComparison`. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG Skein.EnhancedSewing
  AnnularWords Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 100000

open OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.Pointed

lemma runs_principal {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra} (f : DerivedHom A B)
    [IsIso f] :
    graphClass f ⋈ₘ (CategoryTheory.BigradedDG.Morita.pointedCorepresentable B
        ()).toPointedAlgebraHom = (CategoryTheory.BigradedDG.Morita.pointedCorepresentable A
        ()).toPointedAlgebraHom := by
  let v := (representative f).pointed ()
  have h : v.FullyFaithful :=
    (PointedFunctor.fullyFaithful_pointedFunctor ..).mpr (Represents.representative f).qff
  have e :
      v.kernel ≫ᶜ (atObject B ()).basepointEvaluation = (atObject A ()).basepointEvaluation := by
    rw [← v.rightAdjoint_basepointEvaluation, ← KernelClass.assoc, h.kernel_rightAdjoint,
        KernelClass.unit_compose]
  rw [class_corepresentable, class_corepresentable] at e
  exact e

section
variable {A B C : CategoryTheory.BigradedDG.Morita.DGAlgebra}

def AscentChart (x y : MarkedClass A B) (e : ℕ → ℕ → MarkedClass A B) :=
  Refinement (X := alg A) (Y := alg B) x y e

def AscentChart.prepend {x y : MarkedClass B C} {e} (w : AscentChart x y e) (p : MarkedClass A B) :
    AscentChart (p ⋈ₘ x) (p ⋈ₘ y) (fun n d => p ⋈ₘ e n d) :=
  Refinement.prepend (X := alg A) (Y := alg B) (Z := alg C) w p

variable {P Q : CategoryTheory.BigradedDG.Morita.PointedBimodule A B () ()}
  {e : ℕ → ℕ → MarkedClass A B}

def AscentChart.ridge (w : AscentChart P.toPointedAlgebraHom Q.toPointedAlgebraHom e) :
    {r : CategoryTheory.BigradedDG.Morita.PointedFiltration P Q // ∀ n d, (r.layer n d).zeroMark =
        e n d} :=
  Refinement.refinementData (X := alg A) (Y := alg B) w

end

def layer_ascent (R : ComparisonData Unit) :
    AscentChart (CategoryTheory.BigradedDG.Morita.pointedCorepresentable R.gradedAlgebra
        ()).toPointedAlgebraHom
      (graphClass R.algebraComparison ⋈ₘ (CategoryTheory.BigradedDG.Morita.pointedCorepresentable
            R.totalAlgebra ()).toPointedAlgebraHom)
      (fun n d => PointedCat.columnClass R.secondGraded (n+1, d)) := by
  have h := R.column_refinement ()
  erw [IndexedDG.pointedMap_endAlgebra, class_corepresentable, class_corepresentable] at h
  exact h

def evaluation_height {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {a : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B}
    (R : ComparisonData Unit) {T : PointedCat .bigraded} (e : DerivedHom T R.secondGraded) [IsIso e]
    (d : DerivedHom A (PointedCat.weightZero.obj T)) [IsIso d] (y : DerivedHom R.totalAlgebra B)
      [IsIso y]
    (h : Represents (d ≫ PointedCat.homotopical_weightZero.map e ≫ R.algebraComparison ≫ y) a) :
    {r : CategoryTheory.BigradedDG.Morita.UnitFiltration a // ∀ i j, (r.layer i j).zeroMark =
        graphClass d ⋈ₘ PointedCat.columnClass T (i+1,j)} := by
  refine AscentChart.ridge ?_
  erw [← tensor_repr_eq_column a, ← h.graphClass]

  have : IsIso (PointedCat.homotopical_weightZero.map e) :=
    inferInstanceAs (IsIso (PointedCat.homotopical_weightZero.lift.map e))
  have w := (layer_ascent R).prepend (graphClass (d ≫ PointedCat.homotopical_weightZero.map e))
  rw [runs_principal] at w
  rw [← assoc d, graphClass_comp, MarkedClass.assoc, graphClass_comp R.algebraComparison,
      MarkedClass.assoc, runs_principal]
  have p := PointedCat.columnClass_iso (asIso e)
  erw [asIso_hom] at p
  simpa only [p, graphClass_comp, MarkedClass.assoc] using w

section
variable {A : Atlas} {Z : SplitDiagram (AtlasContexts A) DGCat}
  {U : SplitDiagram (AtlasContexts A) CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {T : SplitDiagram (AtlasContexts A) (FilteredCat .bigraded)}
    {z : Pointing Z} {t : Pointing T} {q : DerivedHom U z.endAlgebra}
      {cap : DerivedHom U (FilteredCat.markedAlgebraDiagram t.pointedFiltered)}

def GradedLift.height (f : GradedLift z t q cap) (x : AtlasContexts A)
    {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {a : CategoryTheory.BigradedDG.Morita.AlgebraMorphism B (z.endAlgebra.obj x)}
    (i : DerivedHom B (U.obj x)) [IsIso i]
    {k : DerivedHom (U.obj x) (PointedCat.weightZero.obj (t.pointedFiltered.obj x))} [IsIso k]
    (ek : derivedEval x cap = k)
    {v : DerivedHom (U.obj x) (z.endAlgebra.obj x)} (ev : derivedEval x q = v)
    (h : Represents (i ≫ v) a) :
    {r : CategoryTheory.BigradedDG.Morita.UnitFiltration a // ∀ n j, (r.layer n j).zeroMark =
      graphClass (i ≫ k) ⋈ₘ PointedCat.columnClass (t.pointedFiltered.obj x) (n+1,j)} := by
  subst k; subst v
  refine evaluation_height ((f.toMarked f.balmy).evaluate x) (derivedEval x f.gradedPointingMap) _
    (derivedEval x f.ray) ?_
  rw [← f.lift_at_obj x] at h
  rw [assoc, ← f.eval_endComparison_eq_algebraMap]
  exact h

end
namespace ClassicalComparison
variable {P U W : CategoryTheory.BigradedDG.Morita.IndexedCategory balancedWord}
  {goal : CategoryTheory.BigradedDG.Morita.QuasiFunctor P U id}
  {enter : CategoryTheory.BigradedDG.Morita.QuasiFunctor U W id}
  {C : CategoryTheory.BigradedDG.Morita.DGAlgebra} {q : DerivedHom C (W.endAlgebra Word.nil)}
    (d : ClassicalComparison goal enter q)

abbrev vacuumEndMap := d.compare.endAt Word.nil

end ClassicalComparison

namespace JetRealization
variable {S : PhasePair} (R : S.Reflection) (c : WordRealization .lifted models.annulus)
  (t : torus.Decomposable) (g : Holonomy.JetRealization S)
  {P : CategoryTheory.BigradedDG.Morita.IndexedCategory balancedWord}
    {goal : CategoryTheory.BigradedDG.Morita.QuasiFunctor P (ClassicalComparison.diskWords R c) id}
  {T : SplitDiagram (AtlasContexts annulusAtlas.withDisk) (FilteredCat .bigraded)}
  {z : Pointing T} {rise : DerivedHom (jetPaths (ClassicalComparison.extendedAtlas t))
      (postObj (FilteredCat.weightZero _) T)}

def comparisonAtEndpoint (d : ClassicalComparison goal (ClassicalComparison.enterAnnulus R c)
      (g.mapEnd t))
    (f : g.GradedLift (AtlasComparison.singletonAtlas_decomposable t) z rise)
    {cap : DerivedHom (CategoryTheory.GroupoidCoefficients.functionAlgebra
          CategoryTheory.GroupoidCoefficients.jetGroupSplitting (SurfaceContexts.pathFiber t))
        (PointedCat.weightZero.obj (z.pointedFiltered.obj ClassicalComparison.endSlot))}
    [IsIso cap]
    (h : derivedEval ClassicalComparison.endSlot (gradedRestriction
          (jetLabels (AtlasComparison.singletonAtlas_decomposable t)) z rise) = cap) :
    {r : CategoryTheory.BigradedDG.Morita.UnitFiltration d.vacuumEndMap // ∀ n j,
        (r.layer n j).zeroMark =
      graphClass (d.identification.inv ≫ cap) ⋈ₘ PointedCat.columnClass (z.pointedFiltered.obj ClassicalComparison.endSlot) (n+1,j)} := by
  exact (GradedLift.height f ClassicalComparison.endSlot (a := d.vacuumEndMap) d.identification.inv
      h
    (g.endMap_stitch (AtlasComparison.singletonAtlas_decomposable t) (annulusAtlas.send ())) d.represents :)

end JetRealization
end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! Anchoring the sphere chart. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG Skein.EnhancedSewing
  AnnularWords Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 100000

open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open AtlasComparison FilteredCharts PlacementComparison JetBounds

namespace JetRealization

variable {S : PhasePair} (R : S.Reflection) (g : Holonomy.JetRealization S)

def realization : Realization R.diskAction where
  map := g.mapEnd
  natural s t := g.natural s t R
  reflection s := ⟨_, g.reflection R s⟩

variable {b : CylinderOps} {L : CurrentCharacterization}

theorem reads_comparison {Y : Marked .lifted} (inc : Y.base ⟶ cylinderDiagram S .lifted)
    (l : AtlasComparison SurfaceContexts.jetPaths Y.base) (key : ReflectionSign)
    (follow : ∀ s : annulusAtlas.Decomposable, ReflectionEquivariant
        (jetReflection annularReflections.withDisk s.withDisk key)
      (restrictedAction annularReflections.withDisk s.withDisk Y.base) (l.map s))
    {c : StandardLabels .lifted} (m : MarkedComparison c.band Y)
    (agree : ∀ {A : Atlas} (s : A.Decomposable) (k : A.Key),
      ho (jetPathMap s.withDisk) ≫ l.map s = forgetLabels (m.atlasMap s k))
    {D : AnnularModelAt R.diskAction b models .lifted}
    {lift : WireTransport R.diskAction .lifted} (d : SurfaceRealization Y D lift)
    (room : ∀ {F : ProductChart} (t : F.Decomposable), d.toCylinder t =
      MarkedDG.strict (inc.app (SurfaceContexts.singleContext t)) ≫ MarkedDG.strict (cylinderDiagram.evaluate S .lifted t))
    {r : HolonomyReader D} (song : ReadsComparison m d r) :
    ((ofComparison inc l key follow).realization R).ReadsVacuum r :=
  fun s ρ v => (read_disk_lift inc l key follow m agree d room song s ρ v.val :)

variable {D : ∀ h, AnnularModelAt R.diskAction b models h}
  (tree : JetBounds.JetRealization L ⟨models, D⟩)
   (t : torus.Decomposable)

abbrev MeridianComparison :=
  ClassicalComparison tree.map (ClassicalComparison.enterAnnulus R (D .lifted).words) (g.mapEnd t)

variable {R g tree t}

def annularFiltration (d : MeridianComparison R g tree t)
    (r : CategoryTheory.BigradedDG.Morita.UnitFiltration d.vacuumEndMap) :
    IntegrationFiltration tree models.annulusInTorus where
  classical := d.classical
  compare := d.compare
  inclusion := d.diskMap
  onDisk := d.onDisk
  filtration := r

def torusIdentification (d : MeridianComparison R g tree t)
    (r : CategoryTheory.BigradedDG.Morita.UnitFiltration d.vacuumEndMap) :
    (g.realization R).TorusIdentification t (annularFiltration d r).compareVacuum where
  i := d.identification
  agrees_on_homology := by
    change DerivedBimodule.quasiFunctorClass (g.mapEnd t) = DerivedBimodule.quasiFunctorClass
      d.identification.hom ≫ₜ d.vacuumEndMap.algebraClass
    rw [ClassicalComparison.vacuumEndMap, d.represents, ← DerivedBimodule.quasiFunctorClass_comp,
        Iso.hom_inv_id_assoc]

end JetRealization
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG Skein.EnhancedSewing
  AnnularWords Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 100000

open AtlasComparison Jet.MarkedComparison OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded

lemma includeDisk_strike {A : Atlas} (s : A.Decomposable) (k : A.Key)
    {C : Type*} [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
    {D : Type*} [Category* D] [Relative D] [MonoidalCategory D] [SymmetricCategory D]
    {F : C ⥤ D} [F.Braided] (w : Homotopical F)
    {X : SplitDiagram SurfaceContexts D} {T : SplitDiagram SurfaceContexts C}
    (f : X ⟶ T.postObj F) :
    (restrictToAtlasIncludeDisk s k X).Commutes ((restrictToAtlasIncludeDisk s k T).post w)
      (ho (pullToPost (atlasInclusion diskAtlas_decomposable) f))
      (ho (pullToPost (atlasInclusion s.withDisk) f)) := by
  rw [RestrictionIso.Commutes, PreservesCuts.derivedPull_ho]
  let g := pullToPost (atlasInclusion diskAtlas_decomposable) f
  change ho g ≫ w.hoPostSplit (ho (𝟙 (restrictToAtlas diskAtlas_decomposable T))) =
    ho (𝟙 _) ≫ ho g
  rw [ho_id, HoAction.id, comp_id, ho_id, id_comp]

lemma includeDisk_strike_atoll {D : CoefficientModule GL2Jet.dilationGroup}
    (e : D.SystemWithExcision)
    {A : Atlas} (s : A.Decomposable) (k : A.Key) :
    (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes
      ((restrictToAtlasIncludeDisk s k e.coefficientDiagram).post
        (FilteredCat.homotopical_weightZero _))
      (ho (e.pullBase diskAtlas_decomposable)) (ho (e.pullBase s.withDisk)) :=
  includeDisk_strike s k (FilteredCat.homotopical_weightZero _) e.includeBase

variable {S : PhasePair} {R : S.Reflection} {b : CylinderOps}
  {L : JetBounds.CurrentCharacterization}
    {D : ∀ h, AnnularModelAt R.diskAction b models h}
    {tree : JetBounds.JetRealization L ⟨models, D⟩}
    {Y : SplitDiagram SurfaceContexts DGCat} {inc : Y ⟶ cylinderDiagram S .lifted}
    {key : ReflectionSign}
    {F : reflectedDisk.DiskDiagram ⟨models, D⟩ (reflectedDiagram diskReflections diskAtlas_decomposable Y)}
    {a : DerivedHom (frameSlots diskAtlas .lifted) (underlyingDiagram Y)}

abbrev EquivariantJetComparison
    (Y : SplitDiagram SurfaceContexts DGCat)
    (F : reflectedDisk.DiskDiagram ⟨models, D⟩ (reflectedDiagram diskReflections diskAtlas_decomposable Y))
    (a : DerivedHom (frameSlots diskAtlas .lifted) (underlyingDiagram Y))
    (tree : JetBounds.JetRealization L ⟨models, D⟩)
    (key : ReflectionSign) :=
  Jet.TransverseComparison.Realization F a tree.map.markedMap
    (jetSlotsReflectionAction diskReflections key)

abbrev markedJetMap {l : EquivariantJetComparison Y F a tree key}
    (e : l.filtrationModel.SystemWithExcision) :=
  l.arrow (e.weightedDiagramData _)

abbrev jetMap {l : EquivariantJetComparison Y F a tree key}
    (e : l.filtrationModel.SystemWithExcision) :
    DerivedHom (jetSlots diskAtlas) (underlyingDiagram Y) :=
  (markedJetMap e).extension

abbrev JetComparisonLift {l : EquivariantJetComparison Y F a tree key}
    (e : l.filtrationModel.SystemWithExcision) :=
  ComparisonLift (markedJetMap e).markedExtension (compareWords F) tree.map.markedMap

structure JetExtension {l : EquivariantJetComparison Y F a tree key}
    (e : l.filtrationModel.SystemWithExcision) (inc : Y ⟶ cylinderDiagram S .lifted) where
  comparison : AtlasComparison SurfaceContexts.jetPaths Y
  follow (s : annulusAtlas.Decomposable) :
    ReflectionEquivariant (jetReflection annularReflections.withDisk s.withDisk key) (restrictedAction annularReflections.withDisk s.withDisk Y) (comparison.map s)
  stitched {A : Atlas} (s : A.Decomposable) (k : A.Key) :
    (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes (restrictToAtlasIncludeDisk s k Y)
      ((jetCospan diskAtlas_decomposable).send ≫ jetMap e ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable Y)) (comparison.map s)

  extendedFromDisk {A : Atlas} (s : A.Decomposable) : ExtendedFromDisk A (restrictToAtlas s.withDisk Y).activeCat
  ff (x) : DGCat.QuasiFullyFaithful (inc.app x)
  aligned : F.K = ClassicalComparison.restrictedInclusion inc disk_decomposable

attribute [local instance] IntegrationHypotheses.body IntegrationHypotheses.body_final

namespace JetExtension

variable {l : EquivariantJetComparison Y F a tree key} {e : l.filtrationModel.SystemWithExcision}
  (c : JetExtension e inc)

def activePresentation : Holonomy.JetRealization S :=
  JetRealization.ofComparison inc c.comparison key c.follow

variable [IntegrationHypotheses] [IntegratesModels]

def gradedData {A : Atlas} (s : A.Decomposable) (z : Pointing (e.pulledDiagram s.withDisk))
    (warm : ∀ x, IndexedFiltered.VerticallyAcyclic (z.pointedFiltered.obj x))
    (wide : ExtendedFromDisk A ((e.pulledDiagram s.withDisk).postObj
          (FilteredCat.total _)).activeCat) :
    c.activePresentation.GradedLift s z (ho (e.pullBase s.withDisk)) := by
  have := e.comparison_weakEquiv.isIso
  refine JetRealization.gradedLift s inc c.comparison key c.follow
    (rise₀ := ho e.arc) (w₀ := jetMap e) (markedJetMap e).compatibleMotion
    (ho e.comparison) ?_
    (includeDisk_strike_atoll e s A.base)
    (c.stitched s A.base)
    (IntegratesModels.wide_jetPaths s) (c.extendedFromDisk s) wide c.ff
    (e.pulledDiagram_segal _) z warm
  rw [Homotopical.hoPostSplit_ho]
  exact e.comparison_square

omit [IntegrationHypotheses] [IntegratesModels] in
include c in
lemma boundary_comparison :
    markedInclusion (markedDiagramOfFrame F) ≫ ClassicalComparison.restrictedInclusion inc
      disk_decomposable =
      compareWords F ≫ ClassicalComparison.inWire R (D .lifted).words := by
  rw [← c.aligned]
  exact (compareWords_componentComparison F).symm

def annulusComparison (buck : JetComparisonLift e)
    (ore_ok : InvariantUnderEquivalence jetGroupSplitting) (t : torus.Decomposable) :
    JetRealization.MeridianComparison R c.activePresentation tree t :=
  compareAtMeridian R (D .lifted).words inc c.comparison key c.follow annulusAtlas.base t tree.map
    (IntegratesModels.wide_jetPaths (singletonAtlas_decomposable t))
    (c.extendedFromDisk (singletonAtlas_decomposable t))
    ore_ok (markedJetMap e).markedExtension (jetMap e) (markedJetMap e).via
    (compareWords_obj F) buck c.boundary_comparison
    (c.stitched (singletonAtlas_decomposable t) annulusAtlas.base)

end JetExtension
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra FilteredCharts
  OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Graded
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 90000

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG AtlasComparison
attribute [local instance] DGCat.relativeDK

variable {S : PhasePair} {R : S.Reflection} {L : JetBounds.CurrentCharacterization}
  {b : CylinderOps}
    {D : ∀ h, AnnularModelAt R.diskAction b models h}
    {tree : JetBounds.JetRealization L ⟨models, D⟩}
    {r : HolonomyReader (D .lifted)} {t : torus.Decomposable}

namespace JetRealization
variable {dye : CoefficientModule GL2Jet.dilationGroup} (e : dye.SystemWithExcision)

abbrev AdmitsGradedLift (g : Holonomy.JetRealization S) {A : Atlas} (s : A.Decomposable) :=
  g.GradedLift s (e.generators s.withDisk) (ho (e.pullBase s.withDisk))

def filteredCharts (g : Holonomy.JetRealization S) {A : Atlas} (s : A.Decomposable)
    (h : g.AdmitsGradedLift e s) :
    (g.realization R).GradedRealization e s.withDisk where
  realization := g.endMap s
  gradedLift := h
  evaluates := g.endMap_stitch s

open OAI.CategoryTheory.DG.DerivedBimodule in

private lemma torusIdentification_raised {g : Holonomy.JetRealization S}
    (d : MeridianComparison R g tree t) (v : CategoryTheory.BigradedDG.Morita.UnitFiltration
      d.vacuumEndMap)
    (h : ∀ i j, (v.layer i j).zeroMark =
      graphClass (d.identification.inv ≫ ho (e.o.toUnderlying jetGroupSplitting
            (SurfaceContexts.pathFiber t))) ⋈ₘ
        PointedCat.columnClass ((e.generators (singletonAtlas_decomposable t).withDisk).pointedFiltered.obj ClassicalComparison.endSlot) (i+1, j)) :
    (torusIdentification d v).ShiftedComparison e
      (fun i j => ((annularFiltration d v).filtration.layer i j).zeroMark) := h

set_option maxHeartbeats 200000 in
def ridge {g : Holonomy.JetRealization S} (d : MeridianComparison R g tree t)
    (fs : ∀ {A : Atlas} (s : A.Decomposable), g.AdmitsGradedLift e s)
    (song : (g.realization R).ReadsVacuum r) :
    JetComparison R tree r t e := by
  have w := (WeakEq.iso (e.o.toUnderlying jetGroupSplitting (SurfaceContexts.pathFiber t))).isIso
  have h := g.comparisonAtEndpoint R (D .lifted).words t d (fs (singletonAtlas_decomposable t))
    (cap := ho (e.o.toUnderlying jetGroupSplitting (SurfaceContexts.pathFiber t)))
    (evaluation_restrictionIso e (singletonAtlas_decomposable t).withDisk ClassicalComparison.endSlot)
  exact ⟨annularFiltration d h.val, g.realization R, torusIdentification d h.val, song,
      torusIdentification_raised e d h.val h.property,
    fun s => g.filteredCharts e s (fs s)⟩

end JetRealization

variable {Y : SplitDiagram SurfaceContexts DGCat} {inc : Y ⟶ cylinderDiagram S .lifted}
    {key : ReflectionSign}
    {F : reflectedDisk.DiskDiagram ⟨models, D⟩ (reflectedDiagram diskReflections diskAtlas_decomposable Y)}
    {a : DerivedHom (frameSlots diskAtlas .lifted) (underlyingDiagram Y)}
    {l : EquivariantJetComparison Y F a tree key} {e : l.filtrationModel.SystemWithExcision}

def JetExtension.filteredLift [IntegrationHypotheses] [IntegratesModels]
    (ore_ok : InvariantUnderEquivalence jetGroupSplitting)
    (wide : ∀ {A : Atlas} (s : A.Decomposable), ExtendedFromDisk A
        ((e.pulledDiagram s.withDisk).postObj (FilteredCat.total _)).activeCat)
    (zip : JetComparisonLift e)
    (c : JetExtension e inc) (song : (c.activePresentation.realization R).ReadsVacuum r)
      (t : torus.Decomposable) :
    JetComparison R tree r t e := by
  refine JetRealization.ridge e (c.annulusComparison zip ore_ok t) (fun s =>
    c.gradedData s (e.generators _) (fun x => ?_) (wide s)) song
  exact (e.o.compatibleWeights jetGroupSplitting ((pathGroupoids s.withDisk).presentedGroupoid x) :)

end Holonomy

end

end OAI.Geometry.ExoticSphere
