import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.Geometry.ExoticSphere.Holonomy.AtlasContexts

/-!
The criterion asks when Morita equivalence on disks implies full faithfulness on singleton surface
contexts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

attribute [local instance] DGCat.relativeDK

def DiskMoritaCriterion (A : Atlas) (P : ActiveCat (AtlasContexts A.withDisk) ⥤ DGCat) : Prop :=
  ∀ (X Y : ActiveCat (AtlasContexts A.withDisk) ⥤ DGCat) (f : X ⟶ Y) (a : P ⟶ Y),
    ExtendedFromDisk A X → (∀ i, MoritaEquivalence (a.app i)) →
    (∀ j, MoritaEquivalence (f.app ((DiskInclusion A).obj j))) →
    ∀ l, QuasiFullyFaithful (f.app ⟨AtlasContexts.singleContext A.withDisk l⟩)

end Holonomy

end

end OAI.Geometry.ExoticSphere
