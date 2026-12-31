module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.CBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope

/-! Target `fc:C:descent` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

variable {R : Arith}

structure Query.Answer (q : Query R) : Prop where
  budget : 0 ≤ q.K
  penalty (l : ℝ) (hl : 0 ≤ l) :
    ∃ Y, q.P.Rational Y ∧
      -(q.P.d Y).toReal + l * q.e Y ≤ q.K + l * q.ρ
  accurate (ε : ℝ) (he : 0 < ε) :
    ∃ Y, q.P.Rational Y ∧
      -(q.P.d Y).toReal ≤ q.K * (1 + q.ρ / ε) ∧
      q.e Y ≤ q.ρ + ε
  exact_descent (h : q.ρ = 0) :
    ∃! Y, q.P.Rational Y ∧ (tRight q.W.gen).sub Y = q.X

class PenaltyAPI : Prop where
  descent {R : Arith} (s : R.DescentScope) (q : Query R)
    (rat : (q.P.tensor q.W).Rational q.X) : q.Answer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
