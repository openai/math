module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Base types for affine-prescription rectangles

The angular variable is lifted to nonzero spinors. This keeps
the frame components ordinary functions and allows a simple
complex null-frame notation even for global solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section

/-- Spin-frame coordinate (we work on the punctured space). -/
abbrev Q := ℂ × ℂ

/-- AP coordinates: advanced time, inward depth, spin frame. -/
abbrev Pt := (ℝ × ℝ) × Q

abbrev Pt.v (p : Pt) : ℝ := p.1.1
abbrev Pt.w (p : Pt) : ℝ := p.1.2
abbrev Pt.u (p : Pt) : Q := p.2

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
