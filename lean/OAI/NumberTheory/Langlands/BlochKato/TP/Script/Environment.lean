module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
public import OAI.ArithmeticGeometry.Langlands.Script.StageCat

/-!
# Script environments

Common pair profiles used at every finite arity. Keeping agreement here
lets us name letters and required identities before fixing the arity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script ED

/-- Needed scaling of heights on marks. -/
structure Scales {V : Type} [AddCommGroup V] (h : V → ℝ) : Prop where
  nonneg (v) : 0 ≤ h v
  nsmul (n : ℕ) (v) : h (n • v) = (n : ℝ) ^ 2 * h v

/-- A pair board for each choice of two distinct axes. -/
structure Environment (P V : Type) [AddCommGroup P] [Lattice P] where
  C : StageCat
  pair : (Bool ↪ ℕ) → Board C.cat Bool P V

/-- Basic validity of an environment, not yet including coherence. -/
structure Environment.Valid {P V : Type}
    [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
    [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
    (E : Environment P V) (h : V → ℝ) : Prop where
  complete : LengthComplete E.C.cat
  pair (e) : (E.pair e).Valid h

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
