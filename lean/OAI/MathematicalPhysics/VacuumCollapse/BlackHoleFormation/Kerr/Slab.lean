module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Tick

/-!
# Time slabs

Closed slabs through a terminal time; a slab can be empty
or a singleton.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open Gauge Set

def slab (T : ℝ) (k : ℕ) : Set ℝ :=
  Icc (tick k) (min (tick (k+1)) T)

variable {k : ℕ} {T t : ℝ}

theorem mem_slab :
    t ∈ slab T k ↔ tick k ≤ t ∧ t ≤ tick k + 32 ∧ t ≤ T := by
  rw [slab, mem_Icc, le_min_iff, tick_succ]

theorem slab_subset : slab T k ⊆ Icc 0 T :=
  Icc_subset_Icc (tick_nonneg _) (min_le_right _ _)

theorem mem_slab_current (h : t ∈ Icc 0 T) : t ∈ slab T (current t) :=
  mem_slab.mpr ⟨tick_current_le h.1, (lt_tick_current_succ t).le, h.2⟩

theorem slab_nonempty : (slab T k).Nonempty ↔ tick k ≤ T := by
  rw [slab, nonempty_Icc, le_min_iff, and_iff_right (tick_mono (Nat.le_succ _))]

theorem tick_mem_slab : tick k ∈ slab T k ↔ tick k ≤ T := by
  rw [slab, left_mem_Icc, le_min_iff, and_iff_right (tick_mono (Nat.le_succ _))]

theorem slab_mono (h : t ≤ T) : slab t k ⊆ slab T k :=
  Icc_subset_Icc le_rfl (min_le_min le_rfl h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
