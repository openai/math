module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Output coordinates at the last stage of tuning

Allocator outputs, remaining optical outputs (after detunings), and
additional meters on the expanding chamber geometry.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open SmoothBranching

inductive Meter
  | row (k : Hb.Row)
  | alloc (i : ℤ × ℕ)
  | pin (i : ℕ)
  deriving Inhabited, DecidableEq

variable (job : Hb.Job) (cells : Finset (ℤ × ℕ)) (pins : Finset ℕ)

/-- The used outputs. Cells here index short slab and channel for allocation. -/
def board (job : Hb.Job) (cells : Finset (ℤ × ℕ)) (pins : Finset ℕ) : Finset Meter :=
  job.rows.image Meter.row ∪ cells.image Meter.alloc ∪ pins.image Meter.pin

@[simp] lemma pin_mem_board (i : ℕ) : Meter.pin i ∈ board job cells pins ↔ i ∈ pins := by
  simp [board]

@[simp] lemma row_mem_board (r : Hb.Row) : Meter.row r ∈ board job cells pins ↔ r ∈ job.rows := by
  simp [board]

@[simp] lemma alloc_mem_board (i : ℤ × ℕ) : Meter.alloc i ∈ board job cells pins ↔ i ∈ cells := by
  simp [board]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
