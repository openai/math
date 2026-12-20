module

public import OAI.NumberTheory.BSD.C14.Milestone
public import OAI.NumberTheory.BSD.C13.Milestone

/-!
# Uniform comparison interface
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Second

class Theorem : Prop where
  step {X : Case} {S : ArithSys} (F : Mixed.Bank X S) {C : ℝ} (hC : 0 < C)
    (h : C13.Supply F C) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p, X.E.Good p → ∀ i c, Compare F p R i c

end OAI.NumberTheory.BSD.C14.Second
