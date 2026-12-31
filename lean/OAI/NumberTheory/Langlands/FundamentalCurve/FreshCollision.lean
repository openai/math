module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-!
# Fresh collision

Existence of a rational unary predicate whose self-collision quotient
(using two different axes) is fresh. The positive slope on the diagonal
then follows from the diagonal length theory's initial slope rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

namespace Tower.Active

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {J : Type} [Finite J] {y : J}

/-- Collision using `p` horizontally, `q` vertically. -/
def collision (e : T.Active y) (i : J) {X : B.R.N}
    (p q : T.unary.pred X) : e.R.C :=
  let U := e.F.bundle X
  (U.sat (e.cut (T.axis i p)) ⊔ U.sat (e.cut (T.axis y q))).quot

end Tower.Active

class FreshCollisionAPI : Prop where
  freshCollision {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y : J} {e : T.Active y} [e.Valid]
    (d : e.Diagonal) [d.Good] {i : J} (hi : i ≠ y) :
    ∃ (X : B.R.N) (p : T.unary.pred X), (B.R.ofN X).Rational p.val ∧
      rk p < T.unary.mass X ∧ e.m.IsFresh (e.collision i p p)

namespace Tower.Active.Diagonal
export FreshCollisionAPI (freshCollision)
end Tower.Active.Diagonal

end OAI.NumberTheory.Langlands.FundamentalCurve
