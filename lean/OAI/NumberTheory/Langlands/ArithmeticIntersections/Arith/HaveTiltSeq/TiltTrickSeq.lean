module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.DegreeAlgebra

/-!
# Tilt approximation (statement)
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Topology

/-- Approximate realization of any tilt by rational-cut bonuses,
when there are infinitely many places. -/
class HaveTiltSeq : Prop where
  exists_seq {R : Arith} [Full R] (v : ℕ → R.Place)
      (h : Pairwise fun i j => (v i).Coprime (v j))
      (P : R.Bundle) (J : CutTilt P.Cut) (hJ : J.Uses P.Rational) :
    ∃ Q : ℕ → Form P.gen,
      (∀ t, Tendsto (fun n => (Q n).rep.degree.profit t)
        atTop (𝓝 ((P.degree + J.degree).profit t))) ∧
      (∀ n, (Q n).rep.degree.total = (P.degree + J.degree).total) ∧
      (∀ n (u : P.Cut), P.d u + ↑(J.bonus u) ≤ (Q n).rep.d u) ∧
      (∀ n (B : R.Bundle) (u : (P.tensor B).Cut),
        (P.tensor B).d u + ↑((J.refMap (tRight B.gen).sub).bonus u) ≤
          ((Q n).rep.tensor B).d u)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
