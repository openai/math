module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear

/-!
# Intervals of validity for repeated feedback
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
public section

open Set
open Source (Config)
variable {c : Config} {p : Play c}

/-- In the coupled case, the interval contains the earlier times
of the current block (at each non-seam time). This lets us read
the sensors on-domain for dynamics about a periodic solution. -/
@[expose] def CanRead (p : Play c) (free : Bool) (I : Set ℝ) : Prop :=
  free = false → ∀ (m : ℤ), ∀ t ∈ I, t ∈ Ioo (m*p.L) (m*p.L+p.L) → Icc (m*p.L) t ⊆ I

theorem canRead_left {free : Bool} (hl : 0 < p.L) (m : ℤ) (b : ℝ) :
    p.CanRead free (Icc (m*p.L) b) := /-impl-/ by
  intro _ n t ht h
  refine Icc_subset_Icc ?_ ht.2
  have hm : (m : ℝ) < n+1 :=
    (mul_lt_mul_iff_left₀ hl).mp (by rw [add_mul, one_mul]; exact ht.1.trans_lt h.2)
  have hm' : m < n+1 := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (by omega)) hl.le

theorem canRead_window {free : Bool} (hl : 0 < p.L) {a b}
    (hw : p.Window free a b) : p.CanRead free (Icc a b) := /-impl-/ by
  intro hf
  rw [hw.start hf]
  simpa only [Int.cast_zero, zero_mul] using canRead_left hl 0 b hf

theorem canRead_block (hl : 0 < p.L) (free : Bool) : p.CanRead free p.block := /-impl-/ by
  simpa only [Stage.block, Int.cast_zero, zero_mul] using canRead_left (free := free) hl 0 p.L

theorem canRead_univ (p : Play c) (free : Bool) : p.CanRead free univ := /-impl-/
  fun _ _ _ _ _ => subset_univ _

theorem canRead_free (p : Play c) (I : Set ℝ) : p.CanRead true I := /-impl-/
  fun h => by cases h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
