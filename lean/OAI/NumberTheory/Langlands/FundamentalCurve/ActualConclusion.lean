module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Port.EvalConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Clock.Tracks.ClockGerm
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalConclusion

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


omit [B.R.NeutralTensor] in
private theorem tilt {A : Type} {l : Filter A} (z : T.Z) {u : T.Z} {θ : A → T.Z}
    (h : Tendsto θ l (𝓝 u)) :
    Tendsto (fun j => z * (θ j)⁻¹ * u) l (𝓝 z) := by
  simpa using (tendsto_const_nhds (x := z)).mul h.inv |>.mul_const u

variable [SurveyCore] [Clock.Tracks.Excesses] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

private theorem germ_unary (hi : i ≠ y) :
    T.GermLaw y i (T.axis i) T.sample T.unaryPrimeRead := by
  intro γ θ hθ z s X V L t x xs a gen hx
  apply (T.clock_tracks hi).forecast_near _ (unary_levelled γ)
    (T.unary_beamLaw γ i) z s t x xs a _ (tilt z hθ) gen
  intro j Y k
  change _ = T.residue y i
    (_ * γ.theta T.sample * ((γ.theta T.sample)⁻¹ * _)) (x k)
  rw [mul_assoc, mul_inv_cancel_left]
  exact hx j k

private theorem germ_active {y : I} (e : T.Active i) [e.Valid] (g : J ↪ I) (hi : g i ≠ y) :
    T.GermLaw y (g i) (T.reindex g) e.tower.sample e.primeRead := by
  intro γ θ hθ z s X V L t x xs a gen hx
  apply (T.clock_tracks hi).forecast_near _ (e.levelled γ)
    (e.beamLaw γ g) z s t x xs a _ (tilt z hθ) gen
  intro j Y k
  change _ = T.residue y (g i)
    (_ * γ.theta e.tower.sample * ((γ.theta e.tower.sample)⁻¹ * _)) (x k)
  rw [mul_assoc, mul_inv_cancel_left]
  exact hx j k

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Tower

variable [SurveyCore] [Clock.Tracks.Excesses]

public theorem HaveDiagActual.make : HaveDiagActual where
  toHaveDiagFlat := HaveDiagFlat.make
  toHaveAddress := inferInstance
  toHaveUnaryTape := HaveAxisUnary.make.toHaveUnaryTape
  axisUnary A _ := A.axisUnary_result
  toRankQuotients := inferInstance
  unaryGermLaw _ _ _ := germ_unary
  germLaw := germ_active
  evalLaws d _ _ hi U hU :=
    Port.eval (P := ⟨_, d, hi, U, hU⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve
