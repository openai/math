module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope

/-! A valid base is in scope for descent. -/

public section

namespace OAI.NumberTheory.Langlands

class BaseDescentAPI : Prop where
  scope (B : Base) [B.Valid] : B.R.DescentScope

theorem Base.descentScope [BaseDescentAPI] (B : Base) [B.Valid] :
    B.R.DescentScope := BaseDescentAPI.scope B

end OAI.NumberTheory.Langlands
