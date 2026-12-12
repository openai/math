import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.LocalizationModels
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.CategoryTheory.DG.SplitDiagram.ObjectFactorization
import OAI.CategoryTheory.DG.TensorLocalization
import OAI.Geometry.ExoticSphere.SlotAction.DiagramLocalization

/-!
Admissible systems of denominators admit an objectwise localization preserving the Segal condition.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open _root_.CategoryTheory OAI.CategoryTheory.DG GluingSquare

attribute [local instance] pureLoc_morita sifted_tensor

instance : HasSegalLocalization where
  realize _ _ _ h := h.realize_bijective

end SlotAction

end

end OAI.Geometry.ExoticSphere
