module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ListenMarket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.ToGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.AsymBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.AsymBound

/-!
# Building the market
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open Wide

namespace Offer

variable {I J L K : Type} [Field K]

/-- An old-style offer quotes the following comparison. -/
def toQuote (o : Offer I J L K) (r : Receiver I J) : Quote I L K where
  toGauges := o.gauge.gauges r
  L i := (o.tariff i).factor
  G i := (o.tariff i).charge r i
  D := o.D
  Y := o.H
  d := o.d
  A := o.A
  b := o.b

variable [Fintype I]

lemma levy_eq (o : Offer I J L K) (r : Receiver I J) :
    (o.toQuote r).levy = o.levy := by
  funext; simp [Quote.levy,toQuote,levy,finsum_eq_sum_of_fintype]

lemma fee_eq (o : Offer I J L K) (r : Receiver I J) [Nonempty (r.w : Type)] :
    (o.toQuote r).fee r.model = o.fee r := by
  simp only [Quote.fee,Quote.feeAt,r.model_exposure,fee,finsum_eq_sum_of_fintype]
  rfl

lemma Valid.toQuote [Fintype J] [Nonempty J] {r : Receiver I J} {o : Offer I J L K}
    {y E γ} (ho : o.Valid r y E γ) (hr : r.Valid) :
    (o.toQuote r).Valid r.model y E γ where
  aperture := ho.aperture
  b_nonneg := ho.b_nonneg
  disk := {
    gauges := ho.gauge.gauges hr
    permits i := (ho.tariff i).permits hr
    bound σ x v h i := by
      change ‖MvPolynomial.eval v (((o.gauge.gauges r).Q i).map σ)‖ ≤ _
      rw [Gauge.gauges_eval]
      exact ho.disk σ x v h i
  }

end Offer

variable [VerticalSystem] {N : Type} [Nontrivial N] {B : Samples N}

lemma listen_model {I J L} [Finite L] (r : Receiver I J) [Nonempty (r.w : Type)]
    (B : Samples N) (a : Apt N) (y : I → L → AlgClosure ℚ) :
    listen B a y r.model = B.sensor a y r := by
  funext t v p k
  rw [listen,r.model_f]
  rfl

open Regulator

lemma Engine.law [TestAPI] {R : Regulator B} [R.Law] (e : Engine R) : R.market.Law where
  regular_one := R.regular_one
  regular_mul := Regular.mul
  regular_pull := Regular.pull
  regular_push := Regular.push
  regular_vert := Regular.vert
  regular_lt_top h := (Regular.safe h).lt_top
  regular_losses := Regular.losses
  dil_regular h _ := Dil.regular h
  dil_one := R.dil_one
  dil_congr := Dil.congr
  dil_reparam h _ := Dil.reparam h
  dil_mul := Dil.mul
  dil_pull := Dil.pull
  dil_push := Dil.push
  dil_vert := Dil.vert
  dil_price h _ _ := Dil.price h
  dil_blend h := Dil.blend h
  compare_regular := Compare.regular
  compare_one E := R.compare_one E
  compare_mono := Compare.mono
  compare_mul := Compare.mul
  compare_pull := Compare.pull
  compare_push := Compare.push
  compare_vertAvg := Compare.vertAvg
  compare_bound h e' _ := Compare.bound h e'
  dil_score := R.dil_score
  compare_score E a := R.compare_score a E
  dil_sensor {I J L} _ _ _ _ F a _ _ hy hr := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    let := Fintype.ofFinite L
    have := hr.nonempty
    simpa only [listen_model] using! e.dil F a hy hr.model
  compare_sensor {I J L} _ _ _ _ F a _ _ _ _ _ _ hy hr ho ht hγ hs := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    let := Fintype.ofFinite L
    have := hr.nonempty
    simpa only [listen_model, Offer.levy_eq, Offer.fee_eq] using!
      e.compare F a hy hr.model (ho.toQuote hr) ht hγ hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
