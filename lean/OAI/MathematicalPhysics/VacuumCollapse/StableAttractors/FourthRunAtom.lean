module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroCoupler
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Seam atoms

Seam resolution, grid and finite fibers, for ESplice / ERun.
See also `Run.Book` (seam waves).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)

namespace Region
variable [Epoch] [Cur]

/-- Packet size `h`, also seam collar duration. -/
def h (R : Region) : ℝ := K.val ^ (-R.mesh)

def grid (R : Region) : Grid 3 := Grid.of (fun _ => R.h⁻¹)

abbrev Tile (R : Region) := R.grid.Idx

/-- Increasing cutoff over the seam collar s..s+h. -/
def cut (R : Region) (s : ℝ) (x : X 4) : ℝ :=
  Real.smoothTransition ((x 0 - s) / R.h)

end Region

namespace Fourth.Run

variable (k : Shape)

abbrev Slot (b : k.Pair) := Fin (k.dim (ofLex b).2)

/-- Label of a propagation column: copy/block pair, slot. -/
abbrev Main := (b : k.Pair) × Slot k b

/-- Start columns (WP displacements), or a model fiber. -/
abbrev Fiber := Twin.Idx k.Idx ⊕ Main k

variable [Epoch] [Cur]

/-- One seam atom (always future wave covector in this construction). -/
structure Atom (R : Region) (k : Shape) where
  s : ℝ
  tile : R.Tile
  fiber : Fiber k

variable {R : Region} {k : Shape}

namespace Atom
variable (a : Atom R k)

/-- Spatial seam phase point. -/
def z : X 3 × X 3 := R.grid.phase a.tile

def pt : X 4 := X.cons a.s a.z.1

/-- Frequency. -/
def M : ℝ := len a.z.2

/-- Unit spatial covector (for nonzero frequency). -/
def p : X 3 := a.M⁻¹ • a.z.2

def Start : Prop := ∃ i, a.fiber = .inl i

end Atom
end Fourth.Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
