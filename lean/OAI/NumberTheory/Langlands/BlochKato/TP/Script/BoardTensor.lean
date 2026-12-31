module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView

/-!
# Boards from panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]

variable [Tensor C] [TensorExact C]

/-- Witness of slice identification, used for separating spectators. -/
def Board.Peel (b : Board C α P V) (m : α → Panel C P V) : Prop :=
  ∀ (k : α) [DecidableEq α] (q : α → P),
    ∃ (S : C) (v : (m k).grid.View b.grid (Function.update q k) (tRight S)),
      ∀ p l, (tRight S).colVia (v.frame p) ((m k).ink p l) = b.lane k l (Function.update q k p)

variable (s : Shape) (e : s.pos ≃ α) (m : α → Panel C P V)

def Panel.board : Board C α P V where
  grid := Grid.tensor s e (fun k => (m k).grid)
  lane k l p := pigment s e (fun i => (m i).ink (p i)) k l

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
