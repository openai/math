module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge

/-!
# Face scale from a single-slot factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply

/-- Face scale from a single-slot scale. -/
def slotScale (a : ℝ) (F : Face) : ℝ := ∏ _ ∈ F.slots, a

lemma slotScale_one (F : Face) : slotScale 1 F = 1 := by simp [slotScale]

lemma slotScale_single (a : ℝ) {F : Face} {i} (h : F.slots = {i}) :
    slotScale a F = a := by simp [slotScale, h]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
