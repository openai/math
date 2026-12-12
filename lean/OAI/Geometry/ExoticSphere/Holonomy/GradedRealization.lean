import OAI.CategoryTheory.GroupoidCoefficients.ChangeOfBase
import OAI.Geometry.ExoticSphere.Holonomy.FilteredAtlas

/-!
The vacuum comparison lifts to the graded layers of the surface filtration.
-/

open scoped OAI.CategoryTheory

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.FilteredCharts

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients JetCharts SurfaceContexts
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.RepresentationTheory.Graded

variable {D : CoefficientModule GL2Jet.dilationGroup}

lemma steady_family (e : D.SystemWithExcision) :
    e.o.groupoidSystem.FullyFaithfulOnEquivalences jetGroupSplitting :=
  fun _ _ F _ => (e.excision.dk F).1

namespace Realization.TorusIdentification

variable {R : PhasedCategories} {Q : Realization R} {s : torus.Decomposable}
  {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {p : CategoryTheory.BigradedDG.Morita.AlgebraMorphism B (cylinderVacuumEnd R torus)}
    (z : Q.TorusIdentification s p) (e : D.SystemWithExcision) (E : ℕ → ℕ →
        MarkedClass B CategoryTheory.BigradedDG.Morita.scalarAlgebra)

def ShiftedComparison : Prop :=
  ∀ i j, E i j = graphClass (z.i.inv ≫ ho (e.o.toUnderlying jetGroupSplitting (pathFiber s))) ⋈ₘ
    PointedCat.columnClass (e.o.basedCategory jetGroupSplitting (pathFiber s)) (i+1, j)

variable {z e E}

lemma ShiftedComparison.heightDecomposition (h : z.ShiftedComparison e E)
    (σ : BouquetVacuum.FullyFaithful) (i j) :
    adjointClass z.d ⋈ₘ (e.t.coefficients.edge .annulus i j).zeroMark = E i j :=
  (z.heightDecomposition σ _ _ (e.t.bouquetComparison.base (steady_family e)
        (pushedCenters s annularLoopBasis)) i j).trans
    (h i j).symm

end Realization.TorusIdentification
end Holonomy.FilteredCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.FilteredCharts

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients JetCharts SurfaceContexts
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

open OAI.CategoryTheory.FilteredDG OAI.RepresentationTheory.Graded Skein.SpatialAlgebra
open OAI.CategoryTheory.DG.SplitDiagram (derivedEval)
attribute [local instance] DGCat.relativeDK

variable {A : Atlas}

private lemma evaluation_gradedRestriction_of_spark {C : SplitDiagram (AtlasContexts A) DGCat}
    {T : SplitDiagram (AtlasContexts A) (FilteredCat .bigraded)}
    {c : Pointing C} {t : Pointing T} {f : C ⟶ T.postObj (FilteredCat.weightZero _)}
    {x : AtlasContexts A} {g}
    (h : CompatibleBaseMap c t f x g) :
    derivedEval x (gradedRestriction c t (ho f)) = ho g := by
  rw [evaluation_gradedRestriction, Pointing.derivedEnd_ho, SplitDiagram.derivedEval_ho, ← h.w]
  rfl

variable {D : CoefficientModule GL2Jet.dilationGroup} (e : D.SystemWithExcision)
  (s : A.Decomposable)

abbrev restrictionIso :=
  gradedRestriction (frameDiagramRoots s) (e.generators s) (ho (e.pullBase s))

lemma evaluation_restrictionIso (x : AtlasContexts A) :
    derivedEval x (restrictionIso e s) = ho (e.o.toUnderlying jetGroupSplitting
        ((Holonomy.pathGroupoids s).presentedGroupoid x)) :=
  evaluation_gradedRestriction_of_spark (e.sift_pullBase s x)

private lemma map_active_leg (l m : A.Label) (f : DirectEmbedding (A.productChart l)
      (A.productChart m)) :
    (e.generators s).pointedFiltered.map (AtlasContexts.active_unaryPlacement l m f) =
      e.o.mapBased jetGroupSplitting (placementPaths (s l) (s m) f.toFiberEmbedding) :=
  e.pulledDiagram_map s (AtlasContexts.active_unaryPlacement l m f)

structure NormalizedCharts (s : A.Decomposable) (a : surfaceAlgebras.Layers)
    (T : A.Label → PointedCat .bigraded) where
  mapEmbedding (l m : A.Label) : DirectEmbedding (A.productChart l) (A.productChart m) → (T l ⟶ T m)
  comparisonAt (l : A.Label) : jetFiber (s l) ⟶ PointedCat.weightZero.obj (T l)
  comparison {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    BigradedTrace.LayerChart a k (T l)
  compatible (l m : A.Label) (x : Holonomy.LoopBasis (A.productChart l) .annulus)
      (y : Holonomy.LoopBasis (A.productChart m) .pants) (i : Legs .pants) (f : DirectEmbedding (A.productChart l) (A.productChart m)) :
    x.Along y f i →
      (comparison l x).CollarCompatibility (comparison m y) i (ho (mapEmbedding l m f))
  commutativeModel (l : A.Label) : BigradedTrace.AdmitsCommutativeModel (T l)
  base {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    (comparison l x).base.hom = inducedMap (s l) x ≫ ho (comparisonAt l)

def normalizedCharts :
    NormalizedCharts s e.t.coefficients (fun l => e.o.basedCategory jetGroupSplitting
        (pathFiber (s l))) where
  mapEmbedding l m f := e.o.mapBased jetGroupSplitting (placementPaths (s l) (s m) f.toFiberEmbedding)
  comparisonAt l := e.o.toUnderlying jetGroupSplitting (pathFiber (s l))
  comparison l x := e.t.bouquetComparison.weightIdentification (steady_family e) (pushedCenters (s l) x)
  compatible l m _ _ _ _ h :=
    e.t.bouquetComparison.annulus_to_pants (steady_family e) (braids_along (s l) (s m) h)
  commutativeModel l := e.o.commutative jetGroupSplitting (pathFiber (s l))
  base l x := e.t.bouquetComparison.base (steady_family e) (pushedCenters (s l) x)

section
variable {S : PhasePair} {R : S.Reflection} {Q : Realization R.diskAction}
    {s} {a : surfaceAlgebras.Layers}
    {Y : SplitDiagram (AtlasContexts A) (FilteredCat .bigraded)}
    {t : Pointing Y} {q : DerivedHom (frameDiagramRoots s).endAlgebra
        (distinguishedLabels S s).endAlgebra}
    {cap : DerivedHom (frameDiagramRoots s).endAlgebra (FilteredCat.markedAlgebraDiagram
          t.pointedFiltered)}

def NormalizedCharts.atlasFiltration (m : NormalizedCharts s a (fun l => t.pointedFiltered.obj
        (AtlasContexts.singleContext A l)))
    (leg : ∀ l u f, t.pointedFiltered.map (AtlasContexts.active_unaryPlacement l u f) =
        m.mapEmbedding l u f)
    (basis : ∀ l, derivedEval (AtlasContexts.singleContext A l) cap = ho (m.comparisonAt l))
    (stitch : ∀ l, derivedEval (AtlasContexts.singleContext A l) q = Q.map (s l))
    (folio : GradedLift (distinguishedLabels S s) t q cap) :
    Q.AtlasFiltration a s := by
  let d : ChartFamily a t.pointedFiltered :=
    ⟨m.comparison, fun l u x y i f h => by
      rw [leg]; exact m.compatible l u x y i f h, m.commutativeModel⟩
  refine d.atlasFiltration folio fun l x => ⟨inducedMap (s l) x, ?_,
    congrArg (inducedMap (s l) x ≫ ·) (stitch l)⟩
  rw [basis]
  exact m.base l x

end

namespace Realization

variable {S : PhasePair} {R : S.Reflection}

structure GradedRealization (Q : Realization R.diskAction) (e : D.SystemWithExcision)
    (s : A.Decomposable) where
  realization : DerivedHom (frameDiagramRoots s).endAlgebra (distinguishedLabels S s).endAlgebra
  evaluates (l : A.Label) : derivedEval (AtlasContexts.singleContext A l) realization = Q.map (s l)
  gradedLift : GradedLift (distinguishedLabels S s) (e.generators s) realization (restrictionIso e s)

variable {Q : Realization R.diskAction} {e s}

def GradedRealization.atlasFiltration (m : Q.GradedRealization e s) :
    Q.AtlasFiltration e.t.coefficients s :=
  NormalizedCharts.atlasFiltration (t := e.generators s) (normalizedCharts e s)
    (map_active_leg e s)
    (cap := restrictionIso e s) (fun _ => evaluation_restrictionIso e s _)
    m.evaluates m.gradedLift

end Realization
end Holonomy.FilteredCharts

end

end OAI.Geometry.ExoticSphere
