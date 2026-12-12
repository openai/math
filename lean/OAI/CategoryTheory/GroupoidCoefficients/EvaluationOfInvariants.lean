import OAI.CategoryTheory.GroupoidCoefficients.BouquetInvariants
import OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation

/-!
Evaluation of the cohomology class of an included invariant.
-/

/-! View of horizontal functions on the frame. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  OAI.RepresentationTheory.Algebraic.GL2 BigradedDG _root_.CategoryTheory DG
  OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

namespace MatrixEvaluation
open OAI.Geometry.ExoticSphere.JetCharts

theorem evalClass_includeInvariant (h : PhaseMode) {X : PresentedGroupoid} (l : Holonomy X.V)
    (v : invariantAlgebra (X.holonomySpace (frame h))) (i j) :
    evalClass h l (x := .empty) (y := .empty) (FunctionAlgebra.includeInvariant
        (frameGroupSplitting h) X v).val i j =
      (X.frameSpace h).eval (X.edgeValues l) v.val := by
  obtain ⟨a, ha, hc, hp⟩ := FunctionAlgebra.classOf_includeInvariant (frameGroupSplitting h) v
  erw [hc, evalClass_cl, evalChain_apply]
  refine (congrArg (evaluateEntry h l) ?_).trans (evaluateEntry_coordinateEquiv h l v.val)
  exact ((algebra h X).evalUnit_matrix a i j).symm.trans hp

end MatrixEvaluation

end

end OAI.CategoryTheory.GroupoidCoefficients
