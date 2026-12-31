module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Environment.Coherent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.United

/-! # Witnessed and joinable boards in any finite arity -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands

open ArithmeticGeometry.Langlands.Script ED Join

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

structure Environment.Ready (E : Environment P V)
    (R : LAND.Region) (b : Piers P) (h : V → ℝ) : Prop extends E.Coherent h where
  stage (n : ℕ) (hn : 2 ≤ n) :
    ∃ (D : StageCat) (d : Board D.cat (Fin n) P V),
      LengthComplete D.cat ∧ d.Valid h ∧ d.Witnessed ∧ United R b d.grid ∧
        ∀ e : Bool ↪ Fin n, (E.pair (e.trans Fin.valEmbedding)).Matches d e

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
