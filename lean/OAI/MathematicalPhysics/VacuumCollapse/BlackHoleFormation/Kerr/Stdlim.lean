module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Standard limit of bounded hypervectors
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Filter
open scoped Topology

variable {E : Type*}

/-- Ultralimit (arbitrary if it doesn't exist). -/
def stdlim [TopologicalSpace E] [Nonempty E] (x : Hy E) : E :=
  limUnder uf @x

theorem stdlim_eq [TopologicalSpace E] [Nonempty E] [T2Space E]
    {x : Hy E} {y : E} (h : Near (𝓝 y) x) : stdlim x = y :=
  Tendsto.limUnder_eq h

/-- Existence from boundedness, e.g. in finite-dimensional spaces. -/
theorem near_stdlim [NormedAddCommGroup E] [ProperSpace E]
    (x : Hy E) (h : ‖x‖ ≲ 1) : Near (𝓝 (stdlim x)) x := by
  obtain ⟨C,-,h⟩ := h
  obtain ⟨y,h⟩ := exists_near_of_norm_le (C := C) (x := x)
    (by simpa only [abs_one, mul_one, abs_norm] using h)
  rw [stdlim_eq h]; exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
