module

public import OAI.NumberTheory.Langlands.SeedMarked
public import OAI.NumberTheory.Langlands.NeutralSeed

/-! Preserve seed provenance. -/

@[expose] public section
namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open Real

/-- A natural-score flag whose cuts are all cuts of a flag
witnessing the separation hypothesis (at least with empty
request list), at the same constants. -/
def Origin (A : Ac) [Abel A] [Measured A] (c : ℝ) (d₀ : ℕ) : FlagMark A :=
  fun {I} _ {P} {_} G =>
    d₀ ≤ Fintype.card I ∧ 0 < Fintype.card I ∧ 0 < len A P ∧
    ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))) (w : ℕ → ℝ),
      Monotone w ∧
      (∀ i, i ≤ n → |w i| ≤ c⁻¹ * √(log (Fintype.card I))) ∧
      c * √(log (Fintype.card I)) ≤ F.realSwitch w ∧
      ∀ i, G.ge i = ⊥ ∨
        ∃ j ≤ n, G.ge i = F.ge j ∧ ∀ k < j, w k < w j

end OAI.CategoryTheory.Langlands
