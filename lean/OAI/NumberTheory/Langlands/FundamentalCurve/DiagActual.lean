module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagGerm
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowAxisUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-!
# Combined API for diagonal lengths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]

/-- Prime reading in a realized product. -/
@[instance_reducible]
def Tower.Realization.primeRead [RankQuotients.{0}] (e : T.Realization J)
    (q : PPoint e.base.P) (s : ℝ) : WinRead (T.prod J) :=
  e.evalRead (v := e.base.prime q.1) q.2 s

class HaveDiagActual : Prop extends HaveUnaryGerm, HaveDiagFlat, HaveAddress, HaveAxisUnary where
  evalLaws {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J]
    {y : J} {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good]
    {i : J} {hi : i ≠ y} {U : Profile.Cell T.K} {hU : 0 < U.size}
    (ζ : (d.box i hi U hU).Eval) : d.EvalLaws ζ
  germLaw {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {I J : Type} [Finite I] [Finite J]
    {i : I} {y : J} (e : T.Active i) [e.Valid] (g : I ↪ J) (hi : g i ≠ y) :
    T.GermLaw y (g i) (T.reindex g) e.tower.sample e.primeRead

namespace Tower.Active
export HaveDiagActual (germLaw)
namespace Diagonal
export HaveDiagActual (evalLaws)
end Diagonal
end Tower.Active

end OAI.NumberTheory.Langlands.FundamentalCurve
