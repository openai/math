import OAI.CategoryTheory.DG.DerivedBimodule.AdjointBaseChange
import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.Charge.CapProjection

/-!
A derived base change square of DG algebras gives the base change identity for pointed
quasi-functors.
-/

namespace OAI

noncomputable section

namespace CategoryTheory.DG.DerivedBimodule

theorem DerivedBaseChange.quasiFunctor_baseChange [HasCofModel BigradedDG.Morita.DGAlgebra]
    {A B C D : BigradedDG.Morita.DGAlgebra}
    {i : DerivedHom A B} {u : DerivedHom A C} {v : DerivedHom B D} {k : DerivedHom C D}
    (h : DerivedBaseChange i u v k) :
    BigradedDG.Morita.AlgebraMorphismClass.BaseChange (quasiFunctorClass i) (quasiFunctorClass u)
      (quasiFunctorClass v) (quasiFunctorClass k) := by
  have e := congrArg MarkedClass.asMarkedClass h.flip.markedClass
  simp only [MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_adjointClass,
      MarkedClass.asMarkedClass_graphClass] at e
  exact e

end CategoryTheory.DG.DerivedBimodule
namespace Geometry.ExoticSphere.Charge.ExteriorAction
open OAI.CategoryTheory.DG

theorem bcCancellation [DerivedBimodule.HasCofModel CategoryTheory.BigradedDG.Morita.DGAlgebra] :
    BcCancellation :=
  fun _ g a b => ((DerivedBimodule.SquarePresentation.refl g).arrowBaseChange
      (a.cancel b)).quasiFunctor_baseChange

end Geometry.ExoticSphere.Charge.ExteriorAction

end

end OAI
