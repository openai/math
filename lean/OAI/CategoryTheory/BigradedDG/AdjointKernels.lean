import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction

/-!
The internal Hom of a bar resolution gives a right adjoint kernel and a unit compatible with the
distinguished classes.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

def adjointKernels : Morita.RightAdjoints where
  chooseAdjoint := Morita.QuasiFunctor.rightAdjointData
  pairsBijectively r := fun M => r.enter_bij M () ()
  unitMap r k := ⟨r.insertUnitLeft k.bimodule, r.insertUnitLeft_h k.point⟩

end

end OAI.CategoryTheory.BigradedDG
