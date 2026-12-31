module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OverlapAlg

/-!
# Supply loss slots from aperture at evaluations and prism availability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

lemma overlapRules {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinPlace K) : OverlapRules v where
  add := overlap_add_left v
  comm := overlap_comm v
  depth a b := by
    obtain ⟨D,hd⟩ := exists_depthBound v a b
    exact ⟨D,hd.nonneg,hd⟩
  mono ha hb hd := hd.mono ha hb le_rfl

theorem slotLossAPI_of_prism [PrimeSlotAPI] [∀ R : Arith, R.GroupingKit]
    (prism : ∀ {B : Base} [B.Regular] [B.R.Full] (p : Nat.Primes),
      ∀ {len}, (B.prime p).Focus len → (B.prime p).canSpec.Prismatic len) :
    SlotLossAPI where
  lossSlots := by
    intro B _ _ K X r w P h p
    exact {
      toIsSlots := h.toIsSlots
      prism := prism p
      eval := h.eval_slot p
      sectors := (B.isLocallyConstant_sector p K).range_finite
      rules := fun _ => overlapRules _
    }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
