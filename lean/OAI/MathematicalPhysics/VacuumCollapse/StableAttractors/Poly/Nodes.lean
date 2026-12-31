module

public import Mathlib.Basic.Real.Basic

/-! Sample nodes in `[0,1]`. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly

set_option autoImplicit false

def node (d : ℕ) (i : Fin (d+1)) : ℝ := i.val / ((d+1 : ℕ) : ℝ)

theorem node_mem (d : ℕ) (i : Fin (d+1)) : node d i ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 0 < ((d+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  exact ⟨div_nonneg (Nat.cast_nonneg _) h.le,
    (div_le_one h).mpr (Nat.cast_le.mpr i.isLt.le)⟩

theorem node_injective (d : ℕ) : Function.Injective (node d) := by
  intro i j h
  have hd : 0 < ((d+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  exact Fin.ext <| Nat.cast_injective <| (div_left_inj' hd.ne').mp h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly
