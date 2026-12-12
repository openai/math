import OAI.CategoryTheory.DG.DerivedBimodule.BarTests
import OAI.CategoryTheory.FilteredDG.ColumnModule
import OAI.Geometry.ExoticSphere.BigradedTrace.LayerChart

/-!
Changing the graded presentation of a surface chart transports the base and first jet data.
-/

open scoped OAI.CategoryTheory
namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.DG.DerivedBimodule

variable {c : SurfaceAlgebras} {a : c.Layers} {s : Surface} {X : PointedCat .bigraded}

lemma LayerChart.edge_columnClass (b : LayerChart a s X) (i j : ℕ) :
    (a.edge s i j).zeroMark =
      graphClass b.base.hom ⋈ₘ PointedCat.columnClass X (i+1, j) := by
  rw [← b.agrees_on_base i j]
  exact moduleClass_iso' (b.layer i j).hom

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! ## Changing `OAI.CategoryTheory.FilteredDG` presentation of a chart -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.FilteredDG JetCharts
variable {X X' Y Y' : PointedCat .bigraded} {c : SurfaceAlgebras} {a : c.Layers}

namespace LayerChart

variable (e : Ho.of X ≅ Ho.of X') (d : Ho.of Y ≅ Ho.of Y')
variable {u : LayerChart a .annulus X} {v : LayerChart a .pants Y}
variable {i : Legs .pants} {f : DerivedHom X Y} {g : DerivedHom X' Y'}

lemma transport_base {s} (u : LayerChart a s X) :
    (u.transport e).base.hom = u.base.hom ≫ PointedCat.homotopical_weightZero.map e.hom := rfl

lemma transport_jetCoeff {s} (u : LayerChart a s X) (j n) :
    (u.transport e).jetCoeff j n =
      (DerivedBimodule.quasiFunctorClass (PointedCat.homotopical_weightZero.map e.hom)).algebraMap
        (u.jetCoeff j n) := by
  rw [jetCoeff, jetCoeff, transport_base, DerivedBimodule.quasiFunctorClass_comp,
      CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_algebraMap]

lemma CollarCompatibility.transport (h : u.CollarCompatibility v i f)
    (p : f ≫ d.hom = e.hom ≫ g) :
    (u.transport e).CollarCompatibility (v.transport d) i g := by
  constructor
  · intro n
    rw [transport_jetCoeff, ← CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_algebraMap,
        ← DerivedBimodule.quasiFunctorClass_comp, ← Homotopical.map_comp, ← p,
      Homotopical.map_comp, DerivedBimodule.quasiFunctorClass_comp, CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.comp_algebraMap, h.preserves_jetCoeff, transport_jetCoeff]
  · obtain ⟨t, ht⟩ := h.along
    refine ⟨t ≪≫ (PointedCat.homotopical_weightModules (1, 2)).lift.mapIso e, ?_⟩
    change (t.hom ≫ (PointedCat.homotopical_weightModules (1, 2)).map e.hom) ≫ _ = _
    rw [assoc, ← Homotopical.map_comp, ← p, Homotopical.map_comp, ← assoc, ht, assoc]
    rfl

open OAI.CategoryTheory.DG.DerivedBimodule

lemma returns_columnClass {B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (u : LayerChart a .annulus X) (d : DerivedHom (c.algebra .annulus) B) [IsIso d]
    (g : DerivedHom B (PointedCat.weightZero.obj X)) (p : u.base.hom = d ≫ g) (i j) :
    adjointClass d ⋈ₘ (a.edge .annulus i j).zeroMark =
      graphClass g ⋈ₘ PointedCat.columnClass X (i+1, j) := by
  rw [u.edge_columnClass, p, graphClass_comp, MarkedClass.assoc, ← MarkedClass.assoc,
      adjoint_graph_of_iso, MarkedClass.unit_compose]

end LayerChart

lemma AdmitsCommutativeModel.transport (h : AdmitsCommutativeModel X) (e : Ho.of X ≅ Ho.of X') :
    AdmitsCommutativeModel X' := by
  obtain ⟨P, ⟨d⟩, k⟩ := h
  exact ⟨P, ⟨e.symm ≪≫ d⟩, k⟩

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
