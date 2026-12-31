module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ScalarPres

/-!
# Pair consistency
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]
variable {β : Type} {D : Ac.{0}} [Abel D]

namespace Board

variable [Scalar C] [Measured C] [Scalar D] [Measured D]

/-- Insert one board into another along a pole map and position map.
One exact scalar-compatible functor transports the grids and lanes,
scaling lengths by a specified constant. -/
def Linked (b : Board C α P V) (b' : Board D β P V)
    (i : α → β) (j : (α → P) → β → P) (r : ℝ) : Prop :=
  ∃ F : AF C D, F.Scales r ∧ Scalar.Pres F ∧ ∃ v : b.grid.View b'.grid j F,
    ∀ k l p, F.colVia (v.frame p) (b.lane k l p) = b'.lane (i k) l (j p)

variable [Module ℝ P] [Poles P]

/-- Board link along an embedding of positions, inserting arbitrary fixed
plugs on passive positions (length factor: volume of plugs). -/
def Matches (b : Board C α P V) (b' : Board D β P V) (i : α ↪ β) : Prop :=
  ∀ q : β → P,
    b.Linked b' i (fun p => Function.extend i p q)
      (vol (Function.extend i (fun _ => H P) q))

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
