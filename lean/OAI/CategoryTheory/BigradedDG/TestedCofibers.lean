import OAI.CategoryTheory.BigradedDG.Morita.PointCofiber
import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization

/-!
Tensoring with the residual module realizes the cofiber of the pointed comparison on each test
module.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

def testedCofibers : Morita.HasCofiberModels :=
  fun P => ⟨P.pointCofiber, P.pointCofiber_bound_iff⟩

end

end OAI.CategoryTheory.BigradedDG
