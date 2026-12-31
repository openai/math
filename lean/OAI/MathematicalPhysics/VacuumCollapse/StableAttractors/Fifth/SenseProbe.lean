module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Nodes
public import Mathlib.Tactic.DeriveFintype

/-!
# Detector sample indices

Indices fixed before kit placement and tuning. See Sense.2. Here `grid` gives detector placement targets
(in five phase parameters). See `Spots` for frequency, time and split
targets reusing these indices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

namespace Sense

/-- Interpolation degree used to reserve samples (a standard number,
to be sufficiently large compared to earlier parameters). -/
def degree [Epoch] : ℕ := Epoch.num 29000000
abbrev Node [Epoch] := Fin (degree+1)

/-- Grid axes for edge probe. -/
inductive EdgeAxis
  | grid (i : Fin 5)
  | radial
  | freq
deriving DecidableEq, Fintype

/-- Parameters sampled for one comparison, including two independent
choices of emission time and split (false and true). -/
inductive TestAxis
  | grid (i : Fin 5)
  | freq
  | u (s : Bool)
  | split (s : Bool) (j : Fin 2)
deriving DecidableEq, Fintype

end Sense

open Sense

/--
Triple probes compare one beam pair (first spot) against
a fixed reference pair, including comparisons against itself.
Edge probes test a basis of polarizations.
-/
inductive Probe [Epoch]
  | triple (pair : Fin 3) (nodes : TestAxis → Node)
  | edge (polar : Bool) (nodes : EdgeAxis → Node)
deriving DecidableEq, Fintype, Inhabited

namespace Probe

variable [Epoch]

instance : Encodable Probe := Encodable.ofCountable _

/-- Target grid for detector placement. -/
def grid : Probe → X 5
  | .triple _ n, i => Poly.node _ (n (.grid i))
  | .edge _ n, i => Poly.node _ (n (.grid i))

theorem grid_mem (p : Probe) (i : Fin 5) : p.grid i ∈ Set.Icc (0 : ℝ) 1 := by
  cases p <;> apply Poly.node_mem

end Probe

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
