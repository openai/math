module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.PolesExtend

/-!
# Identity alignment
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
variable [Scalar C] [Measured C] [Scalar D] [Measured D]
variable [Module ℝ P] [Poles P]

theorem Board.Matches.linked_refl [Finite α]
    {b : Board C α P V} {c : Board D α P V} (h : b.Matches c (Function.Embedding.refl α)) :
    b.Linked c id id 1 := by
  have k : b.Linked c id (fun p => Function.extend id p 0)
      (vol (Function.extend id (fun _ => H P) (0 : α → P))) := h 0
  simp only [Function.extend_id, vol_const_H] at k
  exact k

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
