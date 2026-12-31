module

public import OAI.NumberTheory.Langlands.MP

/-!
# Decomposing by epochs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace MP

variable {G ι : Type*} [TopologicalSpace G] [MeasurableSpace G]

theorem support_sup_single (F : MP G ι) :
    F.support.sup (fun i => Finsupp.single i (F i)) = F := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    exact Finsupp.single_le_iff.mpr le_rfl
  · intro i
    by_cases hi : i ∈ F.support
    · exact Finsupp.single_le_iff.mp (Finset.le_sup (f := fun j => Finsupp.single j (F j)) hi)
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact zero_le

theorem support_induction {P : MP G ι → Prop} (F : MP G ι)
    (zero : P 0) (sup : ∀ f g, P f → P g → P (f ⊔ g))
    (single : ∀ i ∈ F.support, P (Finsupp.single i (F i))) : P F := by
  rw [← support_sup_single F]
  exact Finset.sup_induction zero (fun _ h _ => sup _ _ h) single

end MP

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
