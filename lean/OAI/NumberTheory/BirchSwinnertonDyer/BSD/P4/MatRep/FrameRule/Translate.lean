module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Result

/-!
# Translating pairs into pole frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
open Common Hodge Disk

/-- Existence of frames by the pairs theorem. -/
lemma FrameRule.exists_isFrame {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : LocalRep p ι} (h : X.IsDR) (j : ℤ) :
    ∃ B, X.IsFrame j B := by
  obtain ⟨M, hM⟩ := h.exists_isPeriods
  obtain ⟨B, l, u⟩ := pair_frame M j
  exact ⟨B, (X.isFrame_iff j B).mpr (.of_one h hM l u)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
