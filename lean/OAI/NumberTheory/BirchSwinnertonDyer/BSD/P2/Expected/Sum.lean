module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

/-! Adding cuts with expected amplitude. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2
open SharedCat

attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S]
variable {R : ChDiagram (Twist I P S) C}

lemma Expected.plus {ps} {a b}
    (ha : Expected R (a::ps)) (hb : Expected R (b::ps)) :
    Expected R ((a+b)::ps) := by
  let spl (x) (D) := (Slot.appendIso [x] ps R).app D
  constructor
  · intro D
    exact @CochainComplex.isGE_of_iso _ _ _ _ _ (spl _ D).symm _
      ((Slot.addLES a b _ (KSlot R ps) rfl D).isGE₂ _
        (@CochainComplex.isGE_of_iso _ _ _ _ _ (spl _ _) _ (ha.ge _))
        (@CochainComplex.isGE_of_iso _ _ _ _ _ (spl _ _) _ (hb.ge _)))
  · intro D
    exact @CochainComplex.isLE_of_iso _ _ _ _ _ (spl _ D).symm _
      ((Slot.addLES a b _ (KSlot R ps) rfl D).isLE₂ _
        (@CochainComplex.isLE_of_iso _ _ _ _ _ (spl _ _) _ (ha.le _))
        (@CochainComplex.isLE_of_iso _ _ _ _ _ (spl _ _) _ (hb.le _)))


end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
