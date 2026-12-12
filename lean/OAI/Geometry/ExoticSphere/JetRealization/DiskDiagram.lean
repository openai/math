import OAI.CategoryTheory.DG.MarkedTensor
import OAI.Geometry.ExoticSphere.JetBounds.Characterization
import OAI.Geometry.ExoticSphere.JetRealization.DiskOperations

/-!
The annular category and its multiplication give the diagram used to compare disk operations.
-/

/-! Singleton and binary marks for comparing the disk. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Classical
open Module

namespace JetRealization.DiskOperations
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]

open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

attribute [local instance] DGCat.relativeDK

variable {R : PhasedCategories} {b : CylinderOps}

abbrev annularCategory (D : AnnularModel R b) := SurfaceCategory R .lifted D.models.annulus

abbrev multiply (D : AnnularModel R b) :
    (annularCategory D).underlying.indexed ⊗ (annularCategory D).underlying.indexed ⟶
      (annularCategory D).underlying.indexed :=
  (R.binaryOp (stackingOperation b D.models.annulus .lifted)).markedMap

structure DiskDiagram (P : DiskOperations J) (D : AnnularModel R b) (Y : SplitDiagram J DGCat) where
  segal : Y.Segal
  marks : P.Marks Y
  scalarRealization : (diskMatrixLabels J).ScalarRealization Y
  clear (s t : (Y.obj P.one).Obj) : scalarRealization.FullyFaithful s t
  preservesLabels : P.PreservesLabels scalarRealization marks
  K : (Y.obj P.one).marked ⟶ (annularCategory D).underlying.indexed
  ff : MarkedDG.QuasiFullyFaithful K
  pair :
    MarkedDG.strict (Y.split P.cut) ≫ (K ⊗ₘ K) ≫ multiply D =
      MarkedDG.strict (Y.map P.stack) ≫ K
  obj (x) : K.obj (marks.atWord x) = (D.model .lifted).words.obj x
  maps_appendIso (x y) :
    K.arrowUnit (ArrowUnit.ofIso (marks.appendIso x y)) = ArrowUnit.ofIso ((D.model .lifted).tensorIso.app x y)
  read {x y}
      (u : (Y.obj P.one).bundled.cohomology (marks.atWord x) (marks.atWord y))
      (v : (D.model .lifted).words.hom R x y) (h : K.monoidMap (ArrowMonoid.tag u) = ArrowMonoid.tag v)
      (i : x.cols) (j : y.cols) :
    (D.model .lifted).matrices.map v j i =
      scalarRealization.read u ((diskMatrixLabels J).transportIndex (preservesLabels.single y).symm j)
        ((diskMatrixLabels J).transportIndex (preservesLabels.single x).symm i)

end JetRealization.DiskOperations

end

end OAI.Geometry.ExoticSphere
