module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepProof
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
# Square sweep closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

theorem SweepAPI.proved : SweepAPI := by
  open scoped Closed in exact sweepAPI

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
