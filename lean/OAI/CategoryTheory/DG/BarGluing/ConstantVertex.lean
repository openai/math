import OAI.CategoryTheory.DG.BarColimitCriterion
import OAI.Geometry.Skein.CollaredCut.ExcisionCriterion

/-!
Restricting a bar colimit to strings at a single vertex gives a fully faithful comparison under the
prepend condition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor Limits _root_.OAI.CategoryTheory.DG.DGCat

namespace BarGluing
open OAI.Geometry.Skein.CollaredCut

variable [HasBarGluing] [Finality DG.DGCat]

theorem fullyFaithfulComparison_scale {V : Type} {X : VertexString V ⥤ DG.DGCat}
    {A : DG.DGCat} {t : X ⟶ (const _).obj A}
    (v : V)
    (p : Prepend X) (h : IsHocolim (ho t)) :
    FullyFaithfulHocolim (whiskerLeft (CutScale.constant v ⋙ LabeledScale.forget V) t) := by
  have a :=
    fullyFaithfulComparison_mapNode t (fun _ : Unit => v) p (FullyFaithfulHocolim.of_universal h)
  have b :=
    (FullyFaithfulHocolim.res_iff _ ((LabeledScale.uFinal_forget _).preservesHocolim _)).mp a
  let e : LabeledScale Unit ≌ CutScale :=
    CategoryTheory.Equivalence.mk (LabeledScale.size _) (CutScale.constant ())
      (eqToIso (CutScale.size_constant ()).symm) (Iso.refl _)
  exact (FullyFaithfulHocolim.res_iff _ (PreservesHocolim.of_adjunction e.toAdjunction _)).mp b

end BarGluing

end

end OAI.CategoryTheory.DG
