module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Instruments for controlling marks in the other chamber

To the existing `Stab.Meter` (west chart readings, allocator readings)
add an arbitrary finite family of meters on the east metric. These replace
the single additional scalar "pin" meter of the earlier construction.

The meters may have their own adjuster knobs; we let them occupy unused
slots of the existing knob array.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Bichar

/-- East meters. Actual use requires regularity on the live set of
each meter, and compatibility of the meters with the east policy. -/
structure EastDevice where
  rows : Finset ℕ
  keys : Finset Hb.Knob
  Live : Met → (Hb.Knob → ℝ) → Prop
  val : Met → (Hb.Knob → ℝ) → ℕ → ℝ
  /-- How to update the record through a move. -/
  update : Met → (Hb.Knob → ℝ) → Hb.Program → Hb.Program
  deriving Inhabited

namespace EastDevice

variable (d : EastDevice)

def Zero (g : Met) (k : Hb.Knob → ℝ) : Prop :=
  ∀ i ∈ d.rows, d.val g k i = 0

def dval (g : Met) (k : Hb.Knob → ℝ) (h : Met) (dk : Hb.Knob → ℝ) (i : ℕ) : ℝ :=
  deriv (fun t : ℝ => d.val (g + t • h) (k + t • dk) i) 0

end EastDevice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
