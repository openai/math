module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Sound.RawPanel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardTensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.GD
public import OAI.ArithmeticGeometry.Langlands.Script.ULScalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.Coded.CodingBoard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Panel.CodingTensorBoard

/-!
# The environment associated to sound raw wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Center

open Script ED ArithmeticGeometry.Langlands.Script
open scoped Ac

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable {I : Type} {U : UFrame I} {C : StageCat}
variable [Serre.Available.{0}]

variable {A : I → Raw C.cat P}
variable (ha : Raw.Sound U (fun p => max (Poles.width p) 0) A)
variable (γ : ∀ i, ℕ → Pigment V (A i).Y)

def panels (m : Menu) (ℓ : m.α ↪ ℕ) (k : m.α) :=
  ha.panel (fun i => γ i (ℓ k))

@[instance_reducible]
def board (m : Menu) (ℓ : m.α ↪ ℕ) :=
  Panel.board m.s m.e (panels ha γ m ℓ)

@[instance_reducible]
def env : Environment P V where
  C := StageCat.rank U (fun _ => C)
  pair := board ha γ .pair

theorem coded (m : Menu) (ℓ : m.α ↪ ℕ) :
    (board ha γ m ℓ).Coded (Raw.layout A m) (Raw.palette A γ m ℓ) :=
  Panel.board_coded m.s m.e _ (a := fun _ => A) (γ := fun k i => γ i (ℓ k))
    (fun _ => ha.panel_coded _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Center
