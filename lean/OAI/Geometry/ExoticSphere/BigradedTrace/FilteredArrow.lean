import OAI.CategoryTheory.DG.DerivedBimodule.Strictification
import OAI.CategoryTheory.FilteredDG.ComparisonData

/-!
A pair of strict filtered maps is compared in the derived category of arrows of graded objects.
-/

/-! Strict pair of filtered maps with comparison in the derived category of arrows of graded
`OAI.CategoryTheory.FilteredDG` objects. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG

structure FilteredMap (R S : ComparisonData Unit) where
  firstMap : R.first ⟶ S.first
  secondMap : R.second ⟶ S.second
  comparison :
    Ho.of (arrowDiagram (IndexedFiltered.firstGr.map firstMap)) ≅ Ho.of (arrowDiagram (IndexedFiltered.collapse.map secondMap))
  left : hoEval 0 comparison.hom = R.firstComparison.hom
  right : hoEval 1 comparison.hom = S.firstComparison.hom

abbrev zeroInclusionArrow (R : ComparisonData Unit) : ArrowDiagram OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  arrowDiagram (IndexedDG.endAlgebra.map R.zeroIncl)

namespace FilteredMap

variable {R S : ComparisonData Unit}

abbrev filtration (f : FilteredMap R S) : R.secondGraded ⟶ S.secondGraded :=
  IndexedFiltered.secondGr.map f.secondMap

abbrev zeroInclusion (f : FilteredMap R S) : zeroInclusionArrow R ⟶ zeroInclusionArrow S :=
  ArrowDiagram.homMk (PointedCat.zeroPiece.map f.firstMap) (PointedCat.total.map f.firstMap) (by
    change IndexedDG.endAlgebra.map R.zeroIncl ≫ IndexedDG.endAlgebra.map
      (IndexedFiltered.total.map _) =
      IndexedDG.endAlgebra.map (IndexedFiltered.zeroPiece.map _) ≫ IndexedDG.endAlgebra.map S.zeroIncl
    rw [← IndexedDG.endAlgebra.map_comp, ← IndexedDG.endAlgebra.map_comp]
    exact congrArg IndexedDG.endAlgebra.map ((IndexedFiltered.subcategoryIncl _).naturality f.firstMap).symm)

end FilteredMap
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
