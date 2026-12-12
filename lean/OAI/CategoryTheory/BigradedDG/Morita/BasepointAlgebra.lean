import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting
import OAI.CategoryTheory.BigradedDG.Morita.PointedCategories
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

/-!
Passing to the underlying pointed category and the algebra of its basepoint endomorphisms.
-/

/-! ## End algebras at points -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory MonoidalCategory

variable {X Y Z : Under (𝟙_ DG.DGCat)}

abbrev underlyingPointed (X : Under (𝟙_ DG.DGCat)) :=
  atObject (IndexedCategory.ofCategory X.right) (DGAlgebra.marker X)

namespace PointedFunctor

abbrev underlyingPointedMap (f : X ⟶ Y) :
    PointedFunctor (underlyingPointed X) (underlyingPointed Y) :=
  strict (underlyingPointed X) (underlyingPointed Y) f.right (DGAlgebra.maps_marker f)

theorem underlyingPointedMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    underlyingPointedMap (f ≫ g) = underlyingPointedMap f ≫ᵥ underlyingPointedMap g :=
  @strict_comp (underlyingPointed X) (underlyingPointed Y) (underlyingPointed Z) f.right g.right
     (DGAlgebra.maps_marker f) (DGAlgebra.maps_marker g)

theorem underlyingPointedMap_basepointInclusion (X) :
    underlyingPointedMap (DGAlgebra.includeEnd X) = (underlyingPointed X).basepointInclusion := rfl

theorem underlyingPointedMap_pointed {A B : DGAlgebra} (f : A ⟶ B) :
    underlyingPointedMap (DGAlgebra.pointed.map f) =
      (AlgebraMorphismClass.ofFunctor f).asPointedFunctor :=
  (AlgebraMorphismClass.asPointedFunctor_ofMorphism _).symm

theorem onBasepointEnd_strict (f : X ⟶ Y) :
    (underlyingPointedMap f).onBasepointEnd = AlgebraMorphismClass.ofFunctor
      (DGAlgebra.endAlg.map f) := by
  apply onBasepointEnd_eq
  rw [← underlyingPointedMap_pointed, ← underlyingPointedMap_basepointInclusion,
      ← underlyingPointedMap_basepointInclusion, ← underlyingPointedMap_comp,
      ← underlyingPointedMap_comp]
  exact congrArg (underlyingPointedMap ·) (DGAlgebra.pointedAdj.counit.naturality f)

theorem algebraClass_endAlg (f : X ⟶ Y) :
    DerivedBimodule.quasiFunctorClass (ho (DGAlgebra.endAlg.map f)) =
      (underlyingPointedMap f).onBasepointEnd :=
  (DerivedBimodule.quasiFunctorClass_ho _).trans (onBasepointEnd_strict f).symm

end PointedFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
