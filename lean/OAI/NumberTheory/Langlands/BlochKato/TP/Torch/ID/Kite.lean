module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop

/-!
# Two-position test for compact-place identification

Horizontal realization input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

/-- Small defect witness. -/
def LowKite {R : Arith} (A : R.Bundle) (K Y : A.Cut) (v : R.Place) (d ε : ℝ) : Prop :=
  let m := (A.drop K).rank
  let X := (A.sat K ⊔ A.sat Y).quot
  A.Rational K ∧ K ⊔ Y = ⊤ ∧ 0 < m ∧
    R.deg X + v.weight*d*m - 2*R.deg (v.reduce (-d) 0 X) ≤ ε*m

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- One horizontal torsion witness good at two positions. -/
def Kite (L : T.Level) (z : L.Z) (v v' : B.R.Place) (d d' ε : ℝ) : Prop :=
  ∃ (A : B.R.Bundle) (h : A.Neutral) (K Y : A.Cut),
    A.Clear Y ∧ L.D.sub.mem (X := h.inN) K ∧
    LowKite A K Y v d ε ∧
    LowKite A (L.D.eval (X := h.inN) z K) Y v' d' ε

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
