module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Rules
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Fee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine

/-! # Interface to positive-primitive recovery -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open Pad ED Spec

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V]

/-- Input needed: recover pole budgets on box-cost realizations. -/
def UpgradeTask (s : Setup P V) : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ O : Output (Frame.plain (Axes n)) (fee s.h n) (s.eqnAt n) False,
  ∀ [Algebra K0 O.X],
    O.M.B.Closed → Rules s (Set.Iio n) O.M.actor → Rows (Set.Iio n) O.M.actor →
    Nonempty (Upgrade (frame P n) (chargeAt s.h n) O)

/-- Output promised: named actors sit over a working world. -/
def Engraved (s : Setup P V) {w} (W : World (Chart.ofPoles P) w s.h) : Prop :=
  ∃ r : Token P V → W.R,
    (∀ t, Stamp W.B W.E (charge s.h t) (r t)) ∧
    Rules s Set.univ r ∧
    Rows Set.univ r ∧
    ∀ i v d f, (W.m i v).eval d f = r (.eval i v d f)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
