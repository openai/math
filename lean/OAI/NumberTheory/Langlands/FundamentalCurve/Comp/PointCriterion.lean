module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Point
public import OAI.NumberTheory.Langlands.Valid

/-! Output of extraction for finite levels, `fc:component:point`
(algebraic point part). -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

def LevelPoint : Prop :=
  ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid] (q : LieQuotient T.K) [Finite q.G],
    ∃ r, Toric.Point (Nat.card q.G) r {p | ∃ e, (T.motion q).h p e = 1}

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
