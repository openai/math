import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.CategoryTheory.FilteredDG.ComparisonData
import OAI.Geometry.ExoticSphere.JetCharts.CoefficientLayers

/-!
Surface charts compare the base algebra and first positive layer with their classical models,
compatibly with collar maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts OAI.CategoryTheory.FilteredDG
variable {c : SurfaceAlgebras}

structure LayerChart (a : c.Layers) (s : Surface) (X : PointedCat .bigraded) where
  base : Ho.of (c.algebra s) ≅ Ho.of (PointedCat.weightZero.obj X)
  layer (p n : ℕ) : Ho.of (a.layerRep s p n) ≅ Ho.of ((PointedCat.weightModules (p+1, n)).obj X)
  agrees_on_base (p n) : DerivedBimodule.AlgebraModule.homotopical_algebra.map (layer p n).hom = base.hom

namespace LayerChart

variable {a : c.Layers} {s : Surface} {X Y : PointedCat .bigraded}

/-- Charted jet coordinate. -/
def jetCoeff (b : LayerChart a s X) (i : Legs s) (n : ℕ) :
    Morita.AlgebraCohomology (PointedCat.weightZero.obj X) :=
  (DerivedBimodule.quasiFunctorClass b.base.hom).algebraMap ((c.legSeries s i).coefficient n)

/-- Leg behavior at a collar, including comparison of (1,2) layers. -/
structure CollarCompatibility (b : LayerChart a .annulus X) (v : LayerChart a .pants Y)
    (i : Legs .pants) (f : DerivedHom X Y) : Prop where
  preserves_jetCoeff (n) : (DerivedBimodule.quasiFunctorClass (PointedCat.homotopical_weightZero.map f)).algebraMap (b.jetCoeff 0 n) =
    v.jetCoeff i n

  along :
    ∃ e : Ho.of (a.layerRep .annulus 0 2) ≅ Ho.of ((PointedCat.weightModules (1, 2)).obj X),
    e.hom ≫ (PointedCat.homotopical_weightModules (1, 2)).map f =
      ho (a.ray i) ≫ (v.layer 0 2).hom

/-- Move chart across isomorphism. -/
def transport (b : LayerChart a s X) (e : Ho.of X ≅ Ho.of Y) : LayerChart a s Y where
  base := b.base ≪≫ PointedCat.homotopical_weightZero.lift.mapIso e
  layer p n := b.layer p n ≪≫ (PointedCat.homotopical_weightModules (p+1, n)).lift.mapIso e
  agrees_on_base p n := by
    change DerivedBimodule.AlgebraModule.homotopical_algebra.map
      (_ ≫ (PointedCat.homotopical_weightModules _).map _) = _
    rw [Homotopical.map_comp, b.agrees_on_base, PointedCat.forgetModule_weightModules]
    rfl

theorem collarCompatibility (h : c.Compatible)
    (b : LayerChart a .annulus X) (v : LayerChart a .pants Y)
    (i : Legs .pants) (f : DerivedHom X Y)
    (w : (b.layer 0 2).hom ≫ (PointedCat.homotopical_weightModules (1, 2)).map f =
      ho (a.ray i) ≫ (v.layer 0 2).hom) :
    b.CollarCompatibility v i f := by
  refine ⟨fun n => ?_, b.layer 0 2, w⟩
  have p := congrArg DerivedBimodule.AlgebraModule.homotopical_algebra.map w
  rw [Homotopical.map_comp, b.agrees_on_base, PointedCat.forgetModule_weightModules,
      Homotopical.map_comp, v.agrees_on_base,
    Homotopical.map_ho] at p
  change _ = ho (c.legHom .pants i) ≫ _ at p
  rw [jetCoeff, ← Morita.AlgebraMorphismClass.comp_algebraMap,
      ← DerivedBimodule.quasiFunctorClass_comp, p, DerivedBimodule.quasiFunctorClass_comp,
    Morita.AlgebraMorphismClass.comp_algebraMap, jetCoeff, DerivedBimodule.quasiFunctorClass_ho]
  exact congrArg _ (h.leg .pants i n)

end LayerChart

/-- Koszul commutativity at chain level. -/
def GradedCommutative (A : Morita.DGAlgebra) : Prop :=
  ∀ ⦃i j : Degree⦄ ⦃x y⦄, x ∈ A.complex.G i → y ∈ A.complex.G j →
    (A.compPair () () ()).e x y =
      koszulSign i j • (A.compPair () () ()).e y x

def AdmitsCommutativeModel (X : PointedCat .bigraded) : Prop :=
  ∃ Y : PointedCat .bigraded, Nonempty (Ho.of X ≅ Ho.of Y) ∧ GradedCommutative
    (PointedCat.total.obj Y)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
