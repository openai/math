module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply

/-!
Invoice items for singleton and full requests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal

variable {p : ℕ} [Fact p.Prime] {N L I J : Type} [Finite L]
variable {c : LocalScene p N} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}
variable [Process] [Helpers]
open scoped NNRat

namespace Invoice

lemma power_item {a : Offer c.s p N L} (ha : Proper K.osc a.val)
    {g : J → ℕ} (h : Function.Surjective g) :
    Item True c K {a} (a.powers ∘ g) 0 where
  legal := Kit.legal_singleton.mpr ha
  stamp _ := Offer.legal_powers ha
  bound hs _ ht := exact_of (by
    rw [bill_add_singleton hs ha ht,EReal.coe_zero,Probe.shift_zero]
    exact (Function.Surjective.iSup_comp h _).symm)

lemma full_item {x : Book N} {Z : Signal p L} {b : ℝ} (h : K.Open Z) :
    Item True c K (full c.frame x Z b) (fun j : ℕ × ℚ≥0 =>
      (Offer.step c.frame x Z b j.2).powers j.1) 0 where
  legal := h.legal_full
  stamp _ := Offer.legal_powers (h.power _ _)
  bound hs _ ht := exact_of (by
    have hp (q) : Proper K.osc (Offer.step c.frame x Z b q).val := h.power _ _
    rw [EReal.coe_zero,Probe.shift_zero]
    apply le_antisymm
    · rw [bill_add_full hs h ht]
      refine iSup_le fun n => ?_
      rw [bill_add_singleton hs (hp _) ht]
      exact iSup_le fun k => le_iSup_of_le (k,fine n) le_rfl
    · refine iSup_le ?_
      rintro ⟨k,q⟩
      refine le_trans ?_ (bill_mono (K := Kit.add _ {Offer.step c.frame x Z b q}) rfl
        (Set.union_subset_union (Set.Subset.refl _) (Set.singleton_subset_iff.mpr (step_mem_full ..))))
      rw [bill_add_singleton hs (hp _) ht]
      exact le_iSup_of_le k le_rfl)

end Invoice

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
