module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hinge transform and moments

Integration in coordinate `t = a^(p-1)` for `p > 1`.

MS: price:trims:gap and price:trims:momentformula.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

open Real intervalIntegral Set MeasureTheory

def scale (p t : ℝ) := t ^ ((p - 1)⁻¹)

def layer (p : ℝ) (T : ℝ → ℝ) :=
  p * ∫ t in (0 : ℝ)..1, T (scale p t)

variable {p a t : ℝ} {T U : ℝ → ℝ}

lemma scale_nn (p) (ht : 0 ≤ t) : 0 ≤ scale p t := rpow_nonneg ht _

lemma scale_one (hp : 1 < p) (ht : 0 ≤ t) (ht' : t ≤ 1) : scale p t ≤ 1 :=
  rpow_le_one ht ht' (inv_nonneg.mpr (by linarith))

lemma scale_cont (hp : 1 < p) : Continuous (scale p) :=
  continuous_id'.rpow_const fun _ => .inr (inv_nonneg.mpr (by linarith))

lemma scale_mono (hp : 1 < p) (ha : 0 ≤ a) (h : a ≤ t) : scale p a ≤ scale p t :=
  rpow_le_rpow ha h (inv_nonneg.mpr (by linarith))

lemma scale_rpow (hp : 1 < p) (ht : 0 ≤ t) : scale p t ^ (p - 1) = t :=
  rpow_inv_rpow ht (by linarith)

lemma scale_of_rpow (hp : 1 < p) (ha : 0 ≤ a) : scale p (a ^ (p - 1)) = a :=
  rpow_rpow_inv ha (by linarith)

lemma layer_congr (p) (e : ∀ a, 0 ≤ a → T a = U a) : layer p T = layer p U := by
  unfold layer
  congr 1
  apply integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => e _ (scale_nn _ ht.1)

lemma layer_add (hp : 1 < p) (h : Continuous T) (k : Continuous U) :
    layer p (T + U) = layer p T + layer p U := by
  unfold layer
  simp only [Pi.add_apply, ← mul_add]
  rw [intervalIntegral.integral_add ((h.comp' (scale_cont hp)).intervalIntegrable ..)
    ((k.comp' (scale_cont hp)).intervalIntegrable ..)]

lemma layer_mono (hp : 1 < p) (h : Continuous T) (k : Continuous U)
    (e : ∀ a, 0 ≤ a → T a ≤ U a) : layer p T ≤ layer p U :=
  mul_le_mul_of_nonneg_left (integral_mono_on zero_le_one
    ((h.comp' (scale_cont hp)).intervalIntegrable ..)
    ((k.comp' (scale_cont hp)).intervalIntegrable ..)
    (fun _ ht => e _ (scale_nn _ ht.1))) (by linarith)

lemma layer_slice (hp : 1 < p) (x) (ht : 0 ≤ t) :
    p * ∫ s in (0 : ℝ)..t, (x - scale p s) =
      t * (p * x - (p - 1) * scale p t) := by
  have pp : 0 < p - 1 := by linarith
  have qp : 0 < (p - 1)⁻¹ := by positivity
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((scale_cont hp).intervalIntegrable ..),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold scale
  rw [integral_rpow (.inl (by linarith)), Real.zero_rpow (by positivity),
    Real.rpow_add_of_nonneg ht qp.le zero_le_one, rpow_one]
  field_simp
  ring

private lemma layer_hinge (hp : 1 < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    layer p (fun s => max (a - s) 0) = a ^ p := by
  let b := a ^ (p - 1)
  have hb : 0 ≤ b := rpow_nonneg ha _
  have hb' : b ≤ 1 := rpow_le_one ha ha' (by linarith)
  have hs : scale p b = a := scale_of_rpow hp ha
  have cc : Continuous (fun t => max (a - scale p t) 0) :=
    (continuous_const.sub (scale_cont hp)).max continuous_const
  have left : (∫ t in (0 : ℝ)..b, max (a - scale p t) 0) = ∫ t in (0 : ℝ)..b, (a - scale p t) := by
    apply integral_congr
    rw [uIcc_of_le hb]
    exact fun t ht => max_eq_left (sub_nonneg.mpr ((scale_mono hp ht.1 ht.2).trans_eq hs))
  have right : (∫ t in b..1, max (a - scale p t) 0) = ∫ _ in b..1, (0 : ℝ) := by
    apply integral_congr
    rw [uIcc_of_le hb']
    exact fun t ht => max_eq_right (sub_nonpos.mpr (hs.ge.trans (scale_mono hp hb ht.1)))
  unfold layer
  rw [← integral_add_adjacent_intervals (cc.intervalIntegrable 0 b)
      (cc.intervalIntegrable b 1),
    left, right, intervalIntegral.integral_zero, add_zero, layer_slice hp a hb, hs]
  have e := Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hp.le) zero_le_one
  rw [sub_add_cancel, rpow_one] at e
  rw [e]
  dsimp [b]
  ring

def hinges {B : Type} [MeasurableSpace B] (μ : Measure B) (x : B → ℝ) (a : ℝ) :=
  ∫ b, max (x b - a) 0 ∂μ

section
variable {B : Type} [MetricSpace B] [CompactSpace B] [MeasurableSpace B]
  [BorelSpace B] (μ : Measure B) [IsFiniteMeasure μ] {x : B → ℝ}

lemma hinges_cont (h : Continuous x) : Continuous (hinges μ x) := by
  unfold hinges
  rw [← Measure.restrict_univ (μ := μ)]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
  exact ((h.comp continuous_snd).sub continuous_fst).max continuous_const

lemma layer_hinges (hp : 1 < p) (h : Continuous x)
    (hx : ∀ b, x b ∈ Icc 0 1) :
    layer p (hinges μ x) = ∫ b, x b ^ p ∂μ := by
  have cc : Continuous (fun z : ℝ × B => max (x z.2 - scale p z.1) 0) :=
    ((h.comp continuous_snd).sub ((scale_cont hp).comp continuous_fst)).max continuous_const
  unfold layer hinges
  rw [integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_integral_swap,
    ← MeasureTheory.integral_const_mul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le zero_le_one]
    exact layer_hinge hp (hx b).1 (hx b).2
  · rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact cc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

end

lemma layer_eq (hp : 1 < p) (h : Continuous T) :
    IntervalIntegrable (fun a => a ^ (p - 2) * T a) volume 0 1 ∧
    layer p T = p * (p - 1) * ∫ a in (0 : ℝ)..1, a ^ (p - 2) * T a := by
  refine ⟨(intervalIntegrable_rpow' (by linarith)).mul_continuousOn h.continuousOn, ?_⟩
  have pp : 0 < p - 1 := by linarith
  have e := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun a => a ^ (p - 1)) (f' := fun a => (p - 1) * a ^ (p - 1 - 1)) (g := fun t => T (scale p t))
    (continuous_id'.rpow_const (fun _ => .inr pp.le)).continuousOn
    (fun a ha => hasDerivAt_rpow_const (.inl (show 0 < a by simpa using ha.1).ne'))
    (fun a ha => by have : 0 < a := by simpa using ha.1
                    positivity)
  rw [zero_rpow pp.ne', one_rpow] at e
  unfold layer
  rw [← e, mul_assoc, ← intervalIntegral.integral_const_mul (p - 1)]
  congr 1
  apply integral_congr
  rw [uIcc_of_le zero_le_one]
  intro a ha
  dsimp
  rw [scale_of_rpow hp ha.1]
  ring_nf

lemma layer_gap (hp : 1 < p) (h : Continuous T) {A N : ℝ} (hpN : 0 < N) (hn : N ≤ A)
    (cap : ∀ a ∈ Icc (0 : ℝ) 1, T a ≤ A * (1 - a))
    (tail : ∀ a ∈ Icc (0 : ℝ) 1, p * (a ^ (p - 1) * T a) ≤ N) :
    layer p T ≤ N * (1 - 2 * log (N / A)) := by
  have pp : 0 < p := by linarith
  have pos := hpN.trans_le hn
  let w := N / A
  have w0 : 0 < w := div_pos hpN pos
  have w1 : w ≤ 1 := (div_le_one pos).mpr hn
  have wn : A * w = N := mul_div_cancel₀ _ pos.ne'
  have i := (h.comp' (scale_cont hp)).intervalIntegrable (μ := volume)
  have map (t) (ht : 0 ≤ t) (ht' : t ≤ 1) : scale p t ∈ Icc (0 : ℝ) 1 :=
    ⟨scale_nn p ht, scale_one hp ht ht'⟩
  have left :
      p * (∫ t in (0 : ℝ)..w, T (scale p t)) ≤ N * (1 - log w) :=
    calc
      _ ≤ p * ∫ t in (0 : ℝ)..w, A * (1 - scale p t) :=
        mul_le_mul_of_nonneg_left (integral_mono_on w0.le (i ..)
          ((continuous_const.mul (continuous_const.sub (scale_cont hp))).intervalIntegrable ..)
          (fun t ht => cap _ (map t ht.1 (ht.2.trans w1)))) pp.le
      _ = N * (p - (p - 1) * scale p w) := by
        rw [intervalIntegral.integral_const_mul, mul_left_comm, layer_slice hp 1 w0.le, mul_one,
          ← mul_assoc, wn]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hpN.le
        have sc : 0 < scale p w := rpow_pos_of_pos w0 _
        have lg := log_rpow sc (p - 1)
        rw [scale_rpow hp w0.le] at lg
        rw [lg]
        linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos sc) (sub_nonneg.mpr hp.le)]
  have right : p * (∫ t in w..1, T (scale p t)) ≤ N * (-log w) := by
    rw [← intervalIntegral.integral_const_mul]
    have c : ContinuousOn (fun t => N * t⁻¹) (uIcc w 1) := by
      rw [uIcc_of_le w1]
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (w0.trans_le ht.1).ne'))
    calc
      _ ≤ ∫ t in w..1, N * t⁻¹ := by
        apply integral_mono_on w1 ((i ..).const_mul p) c.intervalIntegrable
        intro t ht
        have t0 := w0.trans_le ht.1
        have e := tail _ (map t t0.le ht.2)
        rw [scale_rpow hp t0.le] at e
        rw [← div_eq_mul_inv, le_div_iff₀ t0, mul_assoc, mul_comm _ t]
        exact e
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos w0 zero_lt_one,
        one_div, log_inv]
  rw [layer, ← integral_add_adjacent_intervals (i 0 w) (i w 1), mul_add]
  exact (add_le_add left right).trans_eq (show _ = N * (1 - 2 * log w) by ring)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
