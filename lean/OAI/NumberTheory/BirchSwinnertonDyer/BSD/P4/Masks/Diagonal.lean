module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank

/-!
# Diagonal recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks

open Module BSD.P2 Filter
open scoped Topology

lemma diagonal_seq {l : Filter ℕ} (hl : l ≤ atTop) (p : ℝ → ℕ → Prop)
    (h : ∀ ε > 0, ∀ᶠ n in l, p ε n) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ᶠ n in l, p (δ n) n := by
  classical
  let x (m : ℕ) : ℝ := 1 / (m + 1)
  have hx m : 0 < x m := by unfold x; positivity
  let f (n : ℕ) := Nat.findGreatest (fun m => p (x m) n) n
  have hf : Tendsto f l atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [hl (eventually_ge_atTop m), h _ (hx m)] with n hn h
    exact Nat.le_findGreatest hn h
  refine ⟨x ∘ f, fun _ => hx _, tendsto_one_div_add_atTop_nhds_zero_nat.comp hf, ?_⟩
  filter_upwards [h _ (hx 0)] with n h
  exact Nat.findGreatest_spec (P := fun m => p (x m) n) (Nat.zero_le n) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks
