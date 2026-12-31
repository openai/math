module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Coordinate conventions

`X d := Fin d → ℝ`, with the usual sup norm.
Use `len x` for the Euclidean norm (not `‖x‖`).

On spacetime `X (d+1)` coordinate `0` is temporal. Spatial
coordinates extracted by `X.tail`; conversely prepend time by `X.cons`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

/-- Coordinate space, carrying the sup norm. -/
abbrev X (d : ℕ) := Fin d → ℝ

/-- Euclidean length, on any finite real coordinate space. -/
def len {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

variable {d : ℕ}

/-- Spatial coordinates (discard time coordinate 0). -/
def X.tail (x : X (d + 1)) : X d :=
  fun i => x i.succ

/-- Form a spacetime point from its time and spatial coordinates. -/
def X.cons (t : ℝ) (x : X d) : X (d + 1) :=
  Fin.cons t x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
