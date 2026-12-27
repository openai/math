module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Unfold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-! # Cyclotomic degree computation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl

open P2 P3 Patch Common.Hodge Disk _root_.MeasureTheory MeasureTheory
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (mapRingHom)
variable {p : Nat.Primes}

def cutoff (p : Nat.Primes) (c : ℝ) : (K p)ˣ :=
  Units.map (mapRingHom (Mer.toWLoc p 1)).toMonoidHom (Leg.d p c)

lemma cutoff_apply (c) (q : Phase p) :
    (cutoff p c).val q = Mer.toWLoc p 1 (Mer.dUnit p (freq p c q)).val := rfl

private lemma turn (t : TimeAxis) (q : Phase p)
    (hq : 0 < (t • q).time) :
    (freq p t.t q : ℝ) * Phase.period p =
      t.t + q.time + Phase.period p - (t • q).time := by
  let k := toIcoDiv (Phase.period_pos p) 0 (t.t + q.time)
  have e : (t • q).time = t.t + q.time - k * Phase.period p := by
    unfold k
    obtain ⟨x,hx,rfl⟩ := q.exists_of_mem 0
    rw [Phase.smul_of, Phase.time_of_eq (x := x) (by simpa using hx),
      Phase.time_of, toIcoMod, zsmul_eq_mul]
    rfl
  have hf : freq p t.t q = k + 1 := by
    rw [freq_apply_eq, freqVal, Int.cast_add, Int.cast_one]
    constructor <;> linarith [(t • q).time_mem.2]
  rw [hf, e, Int.cast_add, Int.cast_one]
  ring

private lemma spin (t : TimeAxis) (q : Phase p)
    (hq : 0 < (t • q).time) :
    (p : ℝ) ^ freq p t.t q * q.delta =
      p * Real.exp t.t * (t • q).delta := by
  have hp : Real.exp (Phase.period p) = (p:ℝ) :=
    Real.exp_log (by exact_mod_cast p.2.pos)
  have e (n : ℤ) : (p:ℝ)^n = Real.exp (n * Phase.period p) := by
    rw [Phase.period, ← Real.log_zpow, Real.exp_log]
    exact zpow_pos (by exact_mod_cast p.2.pos) _
  rw [e, ← hp, turn _ _ hq,
    Phase.delta, Phase.delta, sub_eq_add_neg]
  simp only [Real.exp_add, Real.exp_neg]
  field_simp

lemma cutoff_v (c) (q : Phase p) :
    Duration.exponentOf (WLoc.red p 1 ((cutoff p c).val q)) =
      (p : ℝ) ^ freq p c q / (p-1 : ℝ) := by
  rw [cutoff_apply]
  change Duration.exponentOf (WLoc.red p 1 (Mer.toWLoc p 1 (Mer.of p (AInf.d p _)))) = _
  rw [Mer.toWLoc_of, WLoc.red_map, Duration.exponentOf, AInf.valp_red_d]
  rfl

lemma degree_cutoff (p : Nat.Primes) (c) :
    degree p (cutoff p c).val = Real.exp c := by
  let t : TimeAxis := ⟨c,1⟩
  have meas := Phase.measurePreserving_smul p t
  have integ : (∫ q : Phase p, (t • q).delta) = 1 - (p : ℝ)⁻¹ := by
    rw [← integral_map meas.measurable.aemeasurable Phase.measurable_delta.aestronglyMeasurable,
      meas.map_eq, Phase.integral_delta]
  rw [degree, Duration.mass_eq, integral_congr_ae (Duration.valuation_ae _)]
  refine Eq.trans (b := ∫ q : Phase p, p*Real.exp c/(p-1:ℝ) * (t • q).delta)
    (integral_congr_ae ?_) ?_
  · filter_upwards [meas.quasiMeasurePreserving.ae (ae_time_pos p)] with q hq
    rw [SimpleFunc.map_apply, cutoff_v, div_mul_eq_mul_div, spin t q hq,
      div_mul_eq_mul_div]
  · rw [integral_const_mul, integ]
    have hp : (1:ℝ) < p := by exact_mod_cast p.2.one_lt
    have pp : (0:ℝ) < p := zero_lt_one.trans hp
    field_simp [(sub_pos.mpr hp).ne']

lemma degree_umult (x y : (K p)ˣ) :
    degree p (x*y).val = degree p x.val + degree p y.val :=
  degree_mul x.isUnit y.isUnit

lemma Impl.degree_leg (p : Nat.Primes) (l : Leg) :
    degree p (Leg.xiL p 1 l).val = Leg.charge l := by
  induction l using Leg.induction with
  | zero => simp
  | add a b l h =>
    have e : Leg.xiL p 1 (Leg.band a b) = cutoff p b / cutoff p a := by
      rw [Leg.xiL, Leg.xiMer_band, map_div]
      rfl
    rw [Leg.xiL_add, degree_umult, h, e, div_eq_mul_inv, degree_umult, degree_inv,
      degree_cutoff, degree_cutoff, map_add, Leg.charge_band]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl
