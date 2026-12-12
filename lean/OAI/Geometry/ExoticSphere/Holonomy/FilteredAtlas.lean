import OAI.Geometry.ExoticSphere.Holonomy.FilteredComparison
import OAI.Geometry.ExoticSphere.Holonomy.HandlePlacements
import OAI.Geometry.ExoticSphere.Holonomy.SurfaceDiagram

/-!
Extend the comparison along the filtration and identify its maps on vacuum labels.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.FilteredCharts

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients JetCharts SurfaceContexts
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

open BigradedTrace OAI.CategoryTheory.FilteredDG Skein.SpatialAlgebra
open OAI.CategoryTheory.DG.SplitDiagram (derivedEval)
attribute [local instance] DGCat.relativeDK

variable {A : Atlas}

abbrev distinguishedLabels (S : PhasePair) (s : A.Decomposable) :
    Pointing (restrictToAtlas s (cylinderDiagram S .lifted)) :=
  (cylinderDiagram.roots S .lifted).pull (atlasInclusion s)

namespace Realization

variable {S : PhasePair} {R : S.Reflection} {Q : Realization R.diskAction}
  {a : surfaceAlgebras.Layers}

structure AtlasFiltration (Q : Realization R.diskAction) (a : surfaceAlgebras.Layers)
    (s : A.Decomposable) where
  filteredComparison : FilteredComparison (distinguishedLabels S s)
  comparison {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    LayerChart a k (filteredComparison.secondGrPointing.pointedFiltered.obj (AtlasContexts.singleContext A l))
  edge_comparison (l m : A.Label) (x : Holonomy.LoopBasis (A.productChart l) .annulus)
      (y : Holonomy.LoopBasis (A.productChart m) .pants) (i : Legs .pants) (f : DirectEmbedding (A.productChart l) (A.productChart m)) :
    x.Along y f i →
      (comparison l x).CollarCompatibility (comparison m y) i (ho (filteredComparison.secondGrPointing.pointedFiltered.map (AtlasContexts.active_unaryPlacement l m f)))
  commutativeModel (l : A.Label) : AdmitsCommutativeModel (filteredComparison.secondGrPointing.pointedFiltered.obj (AtlasContexts.singleContext A l))
  comparison_eq_chart {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    (comparison l x).base.hom ≫ derivedEval (AtlasContexts.singleContext A l) filteredComparison.endComparison ≫
      derivedEval (AtlasContexts.singleContext A l) filteredComparison.ray = Q.chart (s l) x

def AtlasFiltration.surfaceFiltration {s : A.Decomposable} (d : Q.AtlasFiltration a s)
    {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    Q.SurfaceFiltration a (s l) x where
  filtration := (d.filteredComparison.toMarked d.filteredComparison.balmy).evaluate (AtlasContexts.singleContext A l)
  identify := asIso (derivedEval (AtlasContexts.singleContext A l) d.filteredComparison.ray)
  comparison := d.comparison l x
  commutativeModel := d.commutativeModel l
  commutes := by
    have h := d.comparison_eq_chart l x
    rw [d.filteredComparison.eval_endComparison_eq_algebraMap d.filteredComparison.balmy] at h
    exact h

def surfaceFiltrationViaSingletonAtlas {F : ProductChart} (s : F.Decomposable)
    (d : Q.AtlasFiltration a (Atlas.Decomposable.withDisk (A := singletonAtlas F) (fun _ => s)))
    {k} (x : Holonomy.LoopBasis F k) : Q.SurfaceFiltration a s x :=
  d.surfaceFiltration ((singletonAtlas F).send ()) x

end Realization

structure ChartFamily (a : surfaceAlgebras.Layers) (W : SplitDiagram (AtlasContexts A)
      (PointedCat .bigraded)) where
  comparison {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    LayerChart a k (W.obj (AtlasContexts.singleContext A l))
  edge_comparison (l m : A.Label) (x : Holonomy.LoopBasis (A.productChart l) .annulus)
      (y : Holonomy.LoopBasis (A.productChart m) .pants) (i : Legs .pants) (f : DirectEmbedding (A.productChart l) (A.productChart m)) :
    x.Along y f i →
      (comparison l x).CollarCompatibility (comparison m y) i (ho (W.map (AtlasContexts.active_unaryPlacement l m f)))
  commutativeModel (l : A.Label) : AdmitsCommutativeModel (W.obj (AtlasContexts.singleContext A l))

variable {S : PhasePair} {R : S.Reflection} {Q : Realization R.diskAction}
  {a : surfaceAlgebras.Layers} {s : A.Decomposable}

namespace ChartFamily

variable {W W' : SplitDiagram (AtlasContexts A) (PointedCat .bigraded)}

def transportIso (u : ChartFamily a W) (e : DerivedHom W W') [_root_.CategoryTheory.IsIso e] :
    ChartFamily a W' where
  comparison l x := (u.comparison l x).transport (asIso (derivedEval _ e))
  edge_comparison l m x y i f h :=
    (u.edge_comparison l m x y i f h).transport _ _
      (SplitDiagram.derivedEval_natural (AtlasContexts.active_unaryPlacement l m f) e).symm
  commutativeModel l := (u.commutativeModel l).transport (asIso (derivedEval _ e))

lemma slide_base (u : ChartFamily a W) (e : DerivedHom W W') [_root_.CategoryTheory.IsIso e]
    {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k) :
    ((u.transportIso e).comparison l x).base.hom =
      (u.comparison l x).base.hom ≫ PointedCat.homotopical_weightZero.map
        (derivedEval (AtlasContexts.singleContext A l) e) := rfl

variable {T : SplitDiagram (AtlasContexts A) (FilteredCat .bigraded)} {t : Pointing T}
    {V : SplitDiagram (AtlasContexts A) CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {q : DerivedHom V (distinguishedLabels S s).endAlgebra} {cap : DerivedHom V
        (FilteredCat.markedAlgebraDiagram t.pointedFiltered)}

def atlasFiltration (u : ChartFamily a t.pointedFiltered)
    (f : GradedLift (distinguishedLabels S s) t q cap)
    (p : ∀ {k} (l : A.Label) (x : Holonomy.LoopBasis (A.productChart l) k),
      ∃ d : DerivedHom (surfaceAlgebras.algebra k) (V.obj (AtlasContexts.singleContext A l)),
        (u.comparison l x).base.hom = d ≫ derivedEval (AtlasContexts.singleContext A l) cap ∧
        d ≫ derivedEval (AtlasContexts.singleContext A l) q = Q.chart (s l) x) :
    Q.AtlasFiltration a s where
  filteredComparison := f.toFilteredComparison
  comparison := (u.transportIso f.gradedPointingMap).comparison
  edge_comparison := (u.transportIso f.gradedPointingMap).edge_comparison
  commutativeModel := (u.transportIso f.gradedPointingMap).commutativeModel
  comparison_eq_chart l x := by
    obtain ⟨d, h, h'⟩ := p l x
    rw [slide_base, h, _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc,
        f.lift_at_obj]
    exact h'

end ChartFamily
end Holonomy.FilteredCharts

end

end OAI.Geometry.ExoticSphere
