module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Volume
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridCarpet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment

/-!
# Genuine pair profiles

The PP sharp and mixed bounds hold for the native board at each pair.
Conditioned on a carpet measuring grid plots; see
`Grid.exists_physical` for existence. No assumption on tests being
stable in stages is made here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script
open Spike ED ArithmeticGeometry.Langlands.Script

variable {C : Ac.{0}} [Abel C] [Measured C] [Scalar C]
variable {D P V B : Type} [AddCommGroup P] [Preorder P] [AddCommGroup B] [Lattice B]
variable [Division] [TorsionData]

def Board.Physical (b : Board C Bool B V) (c : Catalog D P)
    (μ : Catalog.MixedRate D V) (j : P → B) : Prop :=
  ∀ a : Carpet K0 b.grid.Space, b.grid.Physical a →
    ∃ Z, c.Volume μ a (fun p => b.grid.wire (j ∘ p)) Z
      (fun i l p => b.lineAt i l (j ∘ p)) 1

def Environment.Genuine (E : Environment B V) (c : Catalog D P)
    (μ : Catalog.MixedRate D V) (j : P → B) : Prop :=
  ∀ e, (E.pair e).Physical c μ j

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
