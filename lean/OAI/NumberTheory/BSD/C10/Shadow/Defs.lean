module

public import OAI.NumberTheory.BSD.Prob.Penalty.Basic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C10

def sh {α : Type*} (W : ℝ → Penalty α → ℝ) (r : α → ℝ)
    (t l : ℝ) (p : Penalty α) (C : α) : ℝ :=
  W t p + W (t-l) p - 2 * W t (Penalty.one l C + p) + l * r C

end OAI.NumberTheory.BSD.C10
