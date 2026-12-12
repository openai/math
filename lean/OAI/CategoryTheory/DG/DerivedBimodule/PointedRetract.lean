import OAI.CategoryTheory.BigradedDG.Morita.PointedCategories
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.DerivedBimodule.Strictification

/-!
Taking the algebra of endomorphisms of the distinguished object retracts the inclusion of DG
algebras into pointed DG categories.
-/

/-! Reduce vertical algebra coverage to model categories on `DG.DGCat`. -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

open MonoidalCategory Limits

def pointedCatRetract : HomotopyRetract BigradedDG.Morita.DGAlgebra (Under (𝟙_ DG.DGCat)) where
  inclusion := BigradedDG.Morita.DGAlgebra.pointed
  retraction := BigradedDG.Morita.DGAlgebra.endAlg
  inclusion_homotopical := fun _ _ _ w => (BigradedDG.Morita.DGAlgebra.pointed_we w).morita
  retraction_homotopical := fun _ _ _ w => BigradedDG.Morita.DGAlgebra.endAlg_we w.1
  aug := 𝟙 _
  weakEq := WeakEq.id _

lemma hasCofModel_alg [HasCofFactorization DG.DGCat] [CofCategory DG.DGCat] [LeftProper DG.DGCat]
    [HasColimitsOfSize.{0, 0} DG.DGCat] :
    HasCofModel OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra :=
  ⟨Under (𝟙_ DG.DGCat), _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨pointedCatRetract⟩⟩

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule

instance : HasCofModel OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra := hasCofModel_alg

end OAI.CategoryTheory.DG.DerivedBimodule
