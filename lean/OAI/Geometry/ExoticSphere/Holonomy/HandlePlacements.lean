import OAI.Geometry.ExoticSphere.BigradedTrace.ChartTransport
import OAI.Geometry.ExoticSphere.Holonomy.VacuumRealization

/-!
Surface filtrations carry comparison maps for the handle placements and the annular edge.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Holonomy.FilteredCharts

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.Algebra.BigradedComplex
open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients JetCharts SurfaceContexts
open scoped OAI.CategoryTheory
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

open BigradedTrace OAI.CategoryTheory.DG.DerivedBimodule

variable {R : PhasedCategories} {F : ProductChart} {a : surfaceAlgebras.Layers}

namespace Realization

structure SurfaceFiltration (Q : Realization R) (a : surfaceAlgebras.Layers) {k}
    (s : F.Decomposable) (x : Holonomy.LoopBasis F k) where
  filtration : CategoryTheory.FilteredDG.ComparisonData Unit
  identify : Ho.of filtration.totalAlgebra ≅ Ho.of (cylinderVacuumEnd R F)
  comparison : LayerChart a k filtration.secondGraded
  commutativeModel : AdmitsCommutativeModel filtration.secondGraded
  commutes : comparison.base.hom ≫ filtration.algebraComparison ≫ identify.hom = Q.chart s x

lemma SurfaceFiltration.comparison_on_generators {Q : Realization R} {k : Surface}
    {s : F.Decomposable} {x : Holonomy.LoopBasis F k}
    (b : Q.SurfaceFiltration a s x) (i n) :
    (quasiFunctorClass b.identify.hom).algebraMap
      ((quasiFunctorClass b.filtration.algebraComparison).algebraMap (b.comparison.jetCoeff i n)) =
      (quasiFunctorClass (Q.chart s x)).algebraMap ((surfaceAlgebras.legSeries k i).coefficient
          n) := by
  rw [← b.commutes, quasiFunctorClass_comp, quasiFunctorClass_comp, comp_algebraMap,
      comp_algebraMap, LayerChart.jetCoeff]

namespace TorusIdentification

variable {Q : Realization R} {s : torus.Decomposable}
  {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {p : CategoryTheory.BigradedDG.Morita.AlgebraMorphism B (cylinderVacuumEnd R torus)}
  (z : Q.TorusIdentification s p)

/-- Handle (or pants) leg behavior, raw. -/
lemma post_leg (σ : BouquetVacuum.FullyFaithful) (h : surfaceAlgebras.Compatible) {k}
    (t : F.Decomposable)
    {x : Holonomy.LoopBasis F k} {i : Legs k}
    (f : DirectEmbedding torus F) (hf : annularLoopBasis.Along x f i) (n) :
    (R.post .lifted torus.cylinder F.cylinder f.toCylinderPlacement).ring
      (p.ring ((quasiFunctorClass z.d).algebraMap
            ((surfaceAlgebras.legSeries .annulus 0).coefficient n))) =
        (quasiFunctorClass (Q.chart t x)).algebraMap ((surfaceAlgebras.legSeries k i).coefficient
            n) := by
  rw [z.ring, ← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_algebraMap (R.post .lifted torus.cylinder F.cylinder f.toCylinderPlacement),
      ← comp_algebraMap,
    Q.chart_leg σ s t hf, quasiFunctorClass_comp, comp_algebraMap, quasiFunctorClass_ho]
  exact congrArg _ (h.leg k i n)

lemma heightDecomposition (σ : BouquetVacuum.FullyFaithful)
    {X : CategoryTheory.FilteredDG.PointedCat .bigraded}
    (u : LayerChart a .annulus X)
    (cap : DerivedHom (jetFiber s) (CategoryTheory.FilteredDG.PointedCat.weightZero.obj X))
    (hu : u.base.hom = inducedMap s annularLoopBasis ≫ cap) (i j) :
    adjointClass z.d ⋈ₘ (a.edge .annulus i j).zeroMark =
      graphClass (z.i.inv ≫ cap) ⋈ₘ CategoryTheory.FilteredDG.PointedCat.columnClass X
        (i+1, j) := by
  have := z.d_iso σ
  exact u.returns_columnClass _ _
    (by rw [hu, d, _root_.CategoryTheory.Category.assoc, Iso.hom_inv_id_assoc]) i j

end TorusIdentification
end Realization
end Holonomy.FilteredCharts

end

end OAI.Geometry.ExoticSphere
