module

public import OAI.NumberTheory.Langlands.FRep.PiBoxDefs

/-! Isomorphic external tensors. -/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k ι : Type} [Field k] [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
  {X Y : ∀ i, FRep k (G i)}

open PiTensorProduct

theorem iso_piBox (h : ∀ i, (X i).Iso (Y i)) : (piBox X).Iso (piBox Y) := by
  let e i := Classical.choice (h i)
  refine ⟨.mk (PiTensorProduct.congr (fun i ↦ (e i).toLinearEquiv)) (fun g ↦ ?_)⟩
  let E i := (e i).toLinearEquiv.toLinearMap
  change PiTensorProduct.map E ∘ₗ PiTensorProduct.map (fun i ↦ (X i).ρ (g i)) =
    PiTensorProduct.map (fun i ↦ (Y i).ρ (g i)) ∘ₗ PiTensorProduct.map E
  rw [← map_comp, ← map_comp]
  exact congrArg PiTensorProduct.map (funext fun i ↦ (e i).isIntertwining' (g i))

end OAI.NumberTheory.Langlands.FRep
