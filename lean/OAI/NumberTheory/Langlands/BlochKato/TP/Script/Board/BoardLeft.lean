module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardMap
public import OAI.CategoryTheory.Langlands.BiexactTensor

/-!
# Exterior spectator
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

/-- Add an exterior spectator. -/
def Board.left (b : Board C α P V) (T : C) : Board C α P V :=
  b.map (tLeft T) (tLeft_exact _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
