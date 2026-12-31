module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline

/-!
# One spacetime in the experiment

Data type `Solution` shared by A and B. See `Valid` for the properties.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

open SmoothBranching

/-- Spacetime in M, on R, with attachment (in N), initial Cauchy surface marking,
and two emitters. As with `Lor.IsEmitter`, emitter curves are specified in phase
space; true indexes the timelike, false the null. -/
structure Solution where
  M : Mfd 4
  N : Mfd 4
  g : Lor M
  R : Set M
  sky : Attachment M N
  σ : V 3 → M
  γ : Bool → ℝ → Tangent M
  a : Bool → ℝ

namespace Solution
variable (s : Solution)

/-- Emitter parameter interval. -/
def I (d : Bool) := Ioo (s.a d) 0

def emit (d : Bool) (t : ℝ) : s.M := (s.γ d t).base
def K (d : Bool) (t : ℝ) : ℝ := s.g.kretsch (s.emit d t)

end Solution

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
