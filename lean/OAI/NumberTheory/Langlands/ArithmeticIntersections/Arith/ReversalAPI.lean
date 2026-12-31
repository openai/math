module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize

/-!
# Reversal existence (API)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

open Cardinal

/-- Every arithmetic has a reversal, preserving infinite size bounds. -/
class ReversalAPI : Prop where
  exists_reversal (R : Arith) :
    ∃ S, Nonempty (Reversal R S) ∧ (∀ κ, ℵ₀ ≤ κ → R.SizeLE κ → S.SizeLE κ)

theorem exists_reversal [ReversalAPI] (R : Arith) : ∃ S, Nonempty (Reversal R S) :=
  let ⟨_, r, _⟩ := ReversalAPI.exists_reversal R
  ⟨_, r⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
