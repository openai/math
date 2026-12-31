module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Champ

/-! # Padded pair constraints on any finite board -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike
open Script Poles

def liftAllowed {C : Ac.{0}} [Abel C] {α P V : Type}
    [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
    (d : Board C α P V) (i : Bool ↪ α) (ε : ℝ)
    (b : Block P V) : Set (b.Index → d.grid.Space) :=
  let w := Function.extend i b.pole 0 + fun _ => strip ε
  Block.constraint (d.grid.wire w) (fun l => d.lineAt (i b.axis) l w) b.col
