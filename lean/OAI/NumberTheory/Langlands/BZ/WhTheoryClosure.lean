module

public import OAI.NumberTheory.Langlands.BZ.WhTheory
import OAI.NumberTheory.Langlands.BZ.WhCalc.WhProbes

/-!
# Closure for WhTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem whTheory : AllWhTheory := by
  intro K _
  constructor
  · intros; exact WhCalc.exactWh _ (by assumption)
  · intros; exact WhCalc.equiv (by assumption)
  · intro _ _ a b n h ψ hψ π τ
    exact (WhCalc.nonzero (h := WhCalc.flip h) hψ).trans and_comm

end OAI.NumberTheory.Langlands.BZ
