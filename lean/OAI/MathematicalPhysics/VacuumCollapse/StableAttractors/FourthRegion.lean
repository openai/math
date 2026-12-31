module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Propagation regions and ruling lines

These labels distinguish the three macroscopic propagation regions I, X (annulus),
X (exterior cylinder) of the manuscript. Each label refers to one coordinate chart
and one construction of fields (which may depend on other parameters).

`Ruling` here means a distinguished central ruling line over a time interval,
including buffers, parametrized as a graph over cylinder time.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Macroscopic propagation regions. -/
inductive Region where
| interior | annulus | exterior
deriving Inhabited, DecidableEq

/-- Ruling line, parametrized over cylinder time. `dir` is the
Euclidean-normalized spatial covector of the ruling direction
(future-pointing), not the spatial velocity. -/
structure Ruling where
  times : Set ℝ
  x : ℝ → X 3
  dir : ℝ → X 3
deriving Inhabited

def Ruling.pt (l : Ruling) (t : ℝ) : X 4 := X.cons t (l.x t)

/-- All spacetime points of a family of line segments. -/
def rulingSet (ls : Set Ruling) : Set (X 4) :=
  {p | ∃ l ∈ ls, ∃ t ∈ l.times, l.pt t = p}

/-- Point is at distance at least `r` from all the ruling lines in spacetime. -/
def Away (ls : Set Ruling) (r : ℝ) (p : X 4) : Prop :=
  ∀ l ∈ ls, ∀ t ∈ l.times, r ≤ dist p (l.pt t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
