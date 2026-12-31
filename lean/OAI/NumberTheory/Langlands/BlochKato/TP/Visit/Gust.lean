module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A reference growth ceiling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

def gust (k : ℕ) : ℝ := Real.exp ((k : ℝ) ^ ((1:ℝ)/1000))

theorem gust_pos (k : ℕ) : 0 < gust k := Real.exp_pos _
