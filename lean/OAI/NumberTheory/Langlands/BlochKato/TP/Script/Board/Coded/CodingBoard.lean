module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment

/-!
# Promise of a raw coding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}
variable [AddCommGroup P] [Lattice P]

/-- A coding that carries raw pigment into the lanes of a board. -/
def Board.Coded (b : Board (U.ranked C).cat α P V) (a : ∀ i, Raw (C i) (α → P))
    (γ : ∀ i, α → Pigment V (a i).Y) : Prop :=
  ∃ c : Raw.Coding a b.grid, ∀ k l p, b.lane k l p = c.cols p (fun i => γ i k l)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
