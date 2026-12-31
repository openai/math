module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridMeet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment.Good.PigmentGood
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.PigmentPull
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles

/-!
# Unary column grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}

open Poles

/-- A grid with elliptic columns. -/
structure Panel (C : Ac.{0}) [Abel C] (P : Type) [SemilatticeSup P] [Nonempty P] (V : Type) where
  grid : Grid C P
  ink (p : P) : Pigment V (grid.obj p)

variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable {C : Ac.{0}} [Abel C] [Scalar C] [Measured C] {P : Type}
variable [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

structure Panel.Valid (m : Panel C P V) (h : V → ℝ) : Prop where
  meet : m.grid.Meet
  size (p : P) : len C (m.grid.obj p) = max (width p) 0
  inc {p q : P} (hp : p ≤ q) : (m.ink q).pull (m.grid.inc hp) = m.ink p
  good (p : P) : (m.ink p).Good h (width p) 1

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
