module

public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

/-! Move anglewise into a bank, fixing a prescribed tiny germ in it. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence


open Filter

variable {I : Type} {U : UFrame I} {S : Store.{0}}

theorem slip {R : S.Region} (h : S.Bank R) {T : (U.store fun _ => S).Region}
    (tiny : (U.store fun _ => S).Tiny T) (le : T ≤ U.cls fun _ => R) :
    ∃ m : I → S.Move, (∀ i, S.act (m i) ⊤ ≤ R) ∧
      (U.store fun _ => S).Agree T (U.cls m) 1 := by
  obtain ⟨t, rfl, ht⟩ := U.store_tiny_lift _ tiny
  choose m a b _ using fun i => h.fresh ((ht i).mono (inf_le_left (a := t i) (b := R)))
  refine ⟨m, fun i => (b i).trans (sup_le inf_le_right le_rfl), ?_⟩
  rw [U.cls_one, U.store_agree]
  filter_upwards [(U.cls_le _ _).mp le] with i hi
  simpa [inf_eq_left.mpr hi] using a i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
