module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment

/-! # Coherent arithmetic pairs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script ED

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

/-- Basic validity together with a witnessed pair matching each axis pair. -/
structure Environment.Coherent (E : Environment P V) (h : V → ℝ) : Prop extends E.Valid h where
  witness (e) : ∃ (D : StageCat) (d : Board D.cat Bool P V),
    LengthComplete D.cat ∧ d.Valid h ∧ d.Witnessed ∧
      (E.pair e).Matches d (Function.Embedding.refl _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
