module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-! # Existence of diagonal data — API -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class DiagonalAPI : Prop where
  exists_diagonal {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (y : J) :
    ∃ (e : T.Active y) (d : e.Diagonal), e.Valid ∧ d.Good

/-- Existence of a surface realization with diagonal data on a finite set of axes.
Requires `[DiagonalAPI]`. -/
theorem Tower.exists_diagonal [DiagonalAPI]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] (y : J) :
    ∃ (e : T.Active y) (d : e.Diagonal), e.Valid ∧ d.Good :=
  DiagonalAPI.exists_diagonal T y

end OAI.NumberTheory.Langlands.FundamentalCurve
