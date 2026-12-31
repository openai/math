module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.EN.SwapDefs

/-!
# Quantitative swap property

Paper 9 SW-R1. Property of the input geometry for replication.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {K : LabelKit}

/-- Distance to the split locus is at most swap displacement. -/
def Swap (G : Geo K) : Prop :=
  ∀ ⦃A B⦄ (x : State G (A.prod B)), ∃ y z,
    dist x (y ⊗ₑ z) ≤ dist (x ⊗ₑ x) (push (swapFirst A B) (x ⊗ₑ x))

end OAI.NumberTheory.Langlands.BlochKato
