import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.FilteredDG.IndexedMonoidalFunctors
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredArrow
import OAI.Geometry.ExoticSphere.BigradedTrace.LayerChart

/-!
Iterated binary splittings of a filtered algebra give the filtered map from a joint to a vertex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG JetCharts

structure FilteredAlgebra where
  filtration : PointedCat .bigraded
  generic : IndexedFiltered.VerticallyAcyclic filtration
  C : Morita.DGAlgebra
  lift : DerivedHom (PointedCat.weightZero.obj filtration) C

def cover (R : ComparisonData Unit) {C : Morita.DGAlgebra} (e : DerivedHom (PointedCat.zeroPiece.obj R.first) C) :
    FilteredAlgebra :=
  ⟨R.secondGraded, R.verticallyAcyclic, C, R.algebraIso.hom ≫ e⟩

namespace FilteredAlgebra

structure LocalChart (v : FilteredAlgebra) {c : SurfaceAlgebras} (a : c.Layers) (s : Surface) where
  layerChart : LayerChart a s v.filtration
  inverts (dia) : ∀ x ∈ c.algebraDenominators s dia,
    IsUnit ((DerivedBimodule.quasiFunctorClass (layerChart.base.hom ≫ v.lift)).algebraMap x)

structure Split (v l r : FilteredAlgebra) where
  filtration : Ho.of v.filtration ≅ Ho.of (l.filtration ⊗ r.filtration)
  C : Ho.of v.C ≅ Ho.of (l.C ⊗ r.C)
  sq :
    v.lift ≫ C.hom =
      PointedCat.homotopical_weightZero.map filtration.hom ≫
      ho (Functor.OplaxMonoidal.δ PointedCat.weightZero l.filtration r.filtration) ≫
      DerivedHom.tensor l.lift r.lift
  pointL : 𝟙_ _ ⟶ l.filtration
  pointR : 𝟙_ _ ⟶ r.filtration

variable {v l r : FilteredAlgebra}

def Split.head (s : Split v l r) : DerivedHom l.filtration v.filtration :=
  ho ((ρ_ _).inv ≫ l.filtration ◁ s.pointR) ≫ s.filtration.inv

def Split.tail (s : Split v l r) : DerivedHom r.filtration v.filtration :=
  ho ((λ_ _).inv ≫ s.pointL ▷ r.filtration) ≫ s.filtration.inv

/-- v splits into n copies of the slot. No condition on locality of the lifts, just their
factorization (and at arity zero no condition). -/
inductive Stack (slot : FilteredAlgebra) : ℕ → FilteredAlgebra → Type _
  | nil {v : FilteredAlgebra} (e : Ho.of v.filtration ≅ Ho.of (𝟙_ _)) :
      Stack slot 0 v
  | cons {n : ℕ} {v t : FilteredAlgebra} (s : Split v slot t)
      (stack : Stack slot n t) : Stack slot (n+1) v

/-- Inlet in the double grading. -/
def Stack.key {n} {v} (stack : Stack l n v) :
    Fin n → DerivedHom l.filtration v.filtration :=
  match stack with
  | .nil _ => Fin.elim0
  | .cons s t =>
    Fin.cases s.head (fun j => t.key j ≫ s.tail)

lemma key_zero {n} (s : Split v l r) (t : Stack l n r) :
    (Stack.cons s t).key 0 = s.head := by
  rw [Stack.key]
  rfl

lemma key_succ {n} (s : Split v l r) (t : Stack l n r) (j : Fin n) :
    (Stack.cons s t).key j.succ = t.key j ≫ s.tail := by
  rw [Stack.key]
  rfl

end FilteredAlgebra
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG JetCharts

/-- Raw presentation of a derived incidence square d (between, typically, comparison arrows).
`joint`, `vertex`, `place` is the raw incidence square as a pair of filtered maps of
filtered `OAI.CategoryTheory.FilteredDG` objects. `west` and `east` give a base change
between these two squares, commuting in the derived category of arrows of algebras. -/
structure IncidenceSquare {c : SurfaceAlgebras} (a : c.Layers) {S T : ArrowDiagram Morita.DGAlgebra}
    (d : DerivedHom S T) where
  joint : ComparisonData Unit
  vertex : ComparisonData Unit
  place : FilteredMap joint vertex
  west : zeroInclusionArrow joint ⟶ S
  east : zeroInclusionArrow vertex ⟶ T
  west_bc : DerivedBimodule.ArrowBaseChange (ho west)
  east_bc : DerivedBimodule.ArrowBaseChange (ho east)
  comm : ho place.zeroInclusion ≫ ho east = ho west ≫ d

  n : ℕ
  slot : FilteredAlgebra
  stack : slot.Stack n (cover joint (ho (west.app 0)))
  ann : slot.LocalChart a .annulus
  pants : (cover vertex (ho (east.app 0))).LocalChart a .pants
  order : Fin n ≃ Legs .pants
  leg (i) : ann.layerChart.CollarCompatibility pants.layerChart (order i)
    (stack.key i ≫ ho place.filtration)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
