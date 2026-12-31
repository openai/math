module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Physical registers: a fixed finite alphabet, at a repetition rate
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

/-- Repetition rate of a finite-label geometry. -/
def HasRate (G : Geo finiteKit) (w : ℝ) : Prop :=
  ∀ A : Lab finiteKit, rate G A = w * Real.log (Nat.card A)

end OAI.NumberTheory.Langlands.EN
