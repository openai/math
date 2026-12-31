module

public import OAI.NumberTheory.Langlands.Degree.RegularCut
public import OAI.NumberTheory.Langlands.FlagChain

/-!
# Grid energy

For a chain, the sum of energies of its cells. In Paper 9 this is
also the squared slope of the Lovász degree at any point scoring
the steps strictly decreasingly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Degree

open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [RankCC L]
variable (D : Degree L) {n : ℕ} (C : FlagChain L n)

/-- Grid energy, unhalved; infinite if some endpoint has value `⊥`. -/
def gridEnergy : ℝ≥0∞ := ∑ i, D.sliceEnergy (C.le i)

theorem gridEnergy_eq (h : ∀ k, D (C.cut k) ≠ ⊥) :
    D.gridEnergy C = ∑ i, (D.slice' (C.le i)).energy :=
  Finset.sum_congr rfl fun _ _ => D.sliceEnergy_eq _ (h _) (h _)

theorem gridEnergy_lt_top : D.gridEnergy C < ⊤ ↔
    (∀ k, D (C.cut k) ≠ ⊥) ∧ ∀ i, (D.slice' (C.le i)).hn.L2 := by
  simp only [gridEnergy, ENNReal.sum_lt_top, Finset.mem_univ, forall_true_left,
    sliceEnergy_lt_top]
  refine ⟨fun h => ⟨?_, fun i => (h i).2.2⟩, fun h i => ⟨h.1 _,h.1 _,h.2 i⟩⟩
  intro k
  cases k using Fin.cases with
  | zero => rw [C.cut_zero]; exact D.bot_ne_bot
  | succ i => exact (h i).2.1

end Degree

end OAI.NumberTheory.Langlands
