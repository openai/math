module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Transverse
public import OAI.NumberTheory.Langlands.Speaks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record

/-!
# Braid fees have no transverse part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

namespace Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

/-- Laws at one braid with prior zero. -/
structure BraidFee {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r}
    (l : t.Label q.G) (w : ℝ) (A C : Profile q.G) : Prop where
  okA : l.SlotOK w A
  okC : l.SlotOK w C
  broadA : A.mass < w
  broadC : C.mass < w
  ratA : (t.T w).Rational (l.kernel w A)
  ratC : (t.T w).Rational (l.kernel w C)
  zero (M : T.Level) (X : M.H.C) : l.Record w A C ((M.horiz false).realize.c X) →
    IsTorsion X ∧ M.transverse X = 0

end Tower

/-- Use for example with `HStage.HasSlots.record_pair`
(`SlotRecord`). -/
class HaveBraidFee : Prop where
  braidFee {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r}
    {l : t.Label q.G} {w A C} :
    (Tower.Level.lie q).IsTape l → l.BraidOK w 0 A C → T.BraidFee l w A C

export HaveBraidFee (braidFee)

end OAI.NumberTheory.Langlands.FundamentalCurve
