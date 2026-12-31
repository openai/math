module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program

/-!
# Output coordinates at the last stage of tuning

As in Ah4.3, Hc7.1: allocator outputs, remaining optical outputs (i.e., after
the detunings) and (if the job is pinned) pin reading. The latter two are also prescribed on
detuned solutions.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

inductive Meter
  | row (k : Hb.Row)
  | alloc (i : ℤ × ℕ)
  | pin
  deriving Inhabited, DecidableEq

variable (job : Hb.Job) (cells : Finset (ℤ × ℕ))

/-- The used outputs. Cells here index short slab and channel for allocation. -/
def board (job : Hb.Job) (cells : Finset (ℤ × ℕ)) : Finset Meter :=
  job.rows.image Meter.row ∪ cells.image Meter.alloc ∪ (if job.pinned then {Meter.pin} else ∅)

@[simp] lemma pin_mem_board : Meter.pin ∈ board job cells ↔ job.pinned = true := by
  cases h : job.pinned <;> simp [board, h]

@[simp] lemma row_mem_board (r : Hb.Row) : Meter.row r ∈ board job cells ↔ r ∈ job.rows := by
  cases h : job.pinned <;> simp [board, h]

@[simp] lemma alloc_mem_board (i : ℤ × ℕ) : Meter.alloc i ∈ board job cells ↔ i ∈ cells := by
  cases h : job.pinned <;> simp [board, h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
