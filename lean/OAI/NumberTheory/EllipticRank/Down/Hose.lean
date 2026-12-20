module
public import OAI.NumberTheory.RankCircuits.Torque.Spar.Margin

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
variable {S A : Obj.{0}}

lemma hose [Testable S] [Nonempty S] [HFinite S] [HFinite A] (x : HP S A) : Testable A := by
  have h : (hcard A : ℝˢ) ≤ hcard S := by
    obtain ⟨s⟩ := ‹Nonempty S›
    have f : IsHFinite S := Fact.out
    revert x s
    standardize with f
    intro x s
    exact_mod_cast Nat.card_le_card_of_injective _ (x.put_injective s)
  rw [testable_iff_card]
  trop only [h,testable_card S]

instance [Testable S] [HIdx S] (x : HP S A) (s : S) : Testable (Margin x s) :=
  have : Nonempty S := ⟨s⟩
  hose (margin x s)
