module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sampling
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Cut

lemma Apart.add_right {ι : Type*} {a b : ι → ℝ} (h : Apart a b) (t : ℝ) :
    Apart (fun i => a i + t) (fun i => b i + t) := by
  refine ⟨(fun i => by simpa using h.1 i),fun i j hij => disjoint_left.mpr (fun x hx hx' => ?_)⟩
  refine disjoint_left.mp (h.2 hij) (show x-t ∈ Ioc _ _ from ?_) ?_ <;>
    rcases hx with ⟨_,_⟩ <;> rcases hx' with ⟨_,_⟩ <;> constructor <;> linarith

namespace WindowSum

def tick (I : Set ℝ) := I.indicator (fun _ => (1:ℂ))

variable (w : WindowSum)

def cumul (x : ℝ) :=
  ∑ i, (Ici (w.t i)).indicator (fun _ => w.a i) x - ∫ t in (0:ℝ)..x, w.density t

def primitive (x : ℝ) := w.cumul x - w.cumul (x + -10)

lemma meas_cumul : Measurable w.cumul := by
  unfold cumul
  refine Measurable.sub (Finset.measurable_sum _ (fun _ _ =>
    measurable_const.indicator measurableSet_Ici)) ?_
  exact (w.short.integrable.continuous_primitive _).measurable

lemma meas_primitive : Measurable w.primitive :=
  w.meas_cumul.sub (w.meas_cumul.comp (measurable_id.add_const _))

lemma run_tick {I : Set ℝ} (hI : MeasurableSet I) :
    w.run (tick I) =
      ∑ i, I.indicator (fun _ => w.a i) (w.t i) - ∫ t in I, w.density t := by
  unfold run tick
  rw [← integral_indicator hI]
  simp_rw [← indicator_mul_right, mul_one]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : w.t i ∈ I <;> simp [hi]

variable {a b : ℝ}

lemma cumul_sub (h : a ≤ b) :
    w.cumul b - w.cumul a = w.run (tick (Ioc a b)) := by
  unfold cumul
  rw [sub_sub_sub_comm, run_tick _ measurableSet_Ioc, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [indicator, mem_Ici, mem_Ioc]
    grind
  · rw [← intervalIntegral.integral_of_le h,
      ← intervalIntegral.integral_add_adjacent_intervals
        (b := a) w.short.integrable.intervalIntegrable w.short.integrable.intervalIntegrable]
    ring

lemma primitive_run (x : ℝ) :
    w.primitive x = w.run (tick (Ioc (x + -10) x)) :=
  w.cumul_sub (by linarith)

lemma cumul_bound (h : a ≤ b) :
    ‖w.cumul b - w.cumul a‖ ≤
      ∑ i, (Ioc a b).indicator (fun _ => ‖w.a i‖) (w.t i) +
      ∫ t in Ioc a b, ‖w.density t‖ := by
  rw [cumul_sub w h, run_tick _ measurableSet_Ioc]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sum_le ..).trans ?_)
    (norm_integral_le_integral_norm _))
  simp_rw [norm_indicator_eq_indicator_norm]
  exact le_refl _

variable {w} {N W : ℝ}

lemma Limited.cumul_total (h : w.Limited N W) : Total w.cumul (2*W) := by
  intro k u v ha
  unfold inc
  apply (Finset.sum_le_sum (fun j _ => w.cumul_bound (ha.1 j))).trans
  rw [Finset.sum_add_distrib, two_mul, Finset.sum_comm]
  refine add_le_add (le_trans ?_ h.sum_atom)
    ((ha.sum_integral_le w.short.integrable.norm (fun _ => norm_nonneg _)).trans h.mass)
  refine Finset.sum_le_sum (fun i _ => ?_)
  by_cases h : ∃ j, w.t i ∈ Ioc (u j) (v j)
  · obtain ⟨j,hj⟩ := h
    rw [Fintype.sum_eq_single j, indicator_of_mem hj]
    intro l hl
    exact indicator_of_notMem (fun hx => disjoint_left.mp (ha.2 hl) hx hj) _
  · push Not at h
    simp [h]

lemma Limited.total (h : w.Limited N W) : Total w.primitive (4*W) := by
  have h' : Total (fun x => w.cumul (x + -10)) (2*W) :=
    fun k u v ha => h.cumul_total k _ _ (ha.add_right (-10))
  exact (h.cumul_total.sub h').mono (by linarith)

lemma Limited.primitive_bound (h : w.Limited N W) (x : ℝ) :
    ‖w.primitive x‖ ≤ 2*W := by
  apply (w.cumul_bound (by linarith)).trans
  rw [two_mul]
  refine add_le_add (le_trans (Finset.sum_le_sum (fun i _ => ?_)) h.sum_atom)
    ((setIntegral_le_integral w.short.integrable.norm (.of_forall fun _ => norm_nonneg _)).trans h.mass)
  rw [indicator]; split
  · exact le_rfl
  · exact norm_nonneg _

lemma Limited.cumul_mod (h : w.Limited N W) (hab : a ≤ b) :
    ‖w.cumul b - w.cumul a‖ ≤ 2*W * (b-a + 1/N) := by
  have hW := h.nonneg
  have hn := h.pos
  let k := (Ioc a (b+1/N)).indicator (fun _ => W)
  have hi : Integrable k := (integrable_indicator_iff measurableSet_Ioc).mpr
    (by unfold IntegrableOn; exact integrable_const _)
  have hk (x) : 0 ≤ k x := by unfold k indicator; split <;> simp [hW]
  apply (w.cumul_bound hab).trans
  rw [mul_assoc, two_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ i, ∫ x in Ioc (w.t i) (w.t i + 1/N), k x := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases hx : w.t i ∈ Ioc a b
        · have he : EqOn k (fun _ => W) (Ioc (w.t i) (w.t i + 1/N)) := by
            intro x hy
            exact indicator_of_mem (show x ∈ Ioc a (b+1/N) from
              ⟨hx.1.trans hy.1, hy.2.trans (by linarith [hx.2])⟩) _
          rw [indicator_of_mem hx, setIntegral_congr_fun measurableSet_Ioc he,
            setIntegral_const, volume_real_Ioc, smul_eq_mul, add_sub_cancel_left,
            max_eq_left (by positivity)]
          exact (h.atom i).trans (by apply le_of_eq; ring)
        · rw [indicator_of_notMem hx]
          exact integral_nonneg hk
      _ ≤ ∫ x, k x := h.apart.sum_integral_le hi hk
      _ ≤ _ := by
        unfold k
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, volume_real_Ioc, smul_eq_mul,
          max_eq_left (by linarith [one_div_pos.mpr hn])]
        exact le_of_eq (by ring)
  · apply (integral_mono w.short.integrable.norm.integrableOn (integrable_const _) h.sup).trans
    rw [setIntegral_const, volume_real_Ioc, smul_eq_mul, max_eq_left (by linarith), mul_comm]
    gcongr; exact le_add_of_nonneg_right (by positivity)

lemma Limited.modulus (h : w.Limited N W) (x y : ℝ) :
    ‖w.primitive x - w.primitive y‖ ≤ 4*W * (|x-y| + 1/N) := by
  wlog hy : y ≤ x generalizing x y
  · rw [norm_sub_rev, abs_sub_comm]; exact this y x (by linarith)
  rw [primitive, primitive, sub_sub_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy)]
  apply (norm_sub_le ..).trans
  apply (add_le_add (h.cumul_mod hy) (h.cumul_mod (by linarith))).trans
  exact le_of_eq (by ring)

/-! ### Fourier multiplier of the primitive -/

def box := tick (Ico 0 10)

lemma box_short : Short box := by
  have h := (Short.of_cont_indicator (f := fun _ => 1) continuous_const
    (show IsCompact (Icc 0 10 : Set ℝ) from isCompact_Icc)).indicator
    (show MeasurableSet (Ico 0 10 : Set ℝ) from measurableSet_Ico)
  rw [indicator_indicator, inter_eq_self_of_subset_left Ico_subset_Icc_self] at h
  exact h

private def conv (f g : ℝ → ℂ) (x : ℝ) := ∫ t, f t * g (x-t)

private lemma hat_conv {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    hat (conv f g) ξ = hat f ξ * hat g ξ := by
  refine Eq.trans ?_ (integral_convolution (.mul ℝ ℂ) (int_phase hf ξ) (int_phase hg ξ))
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [conv,convolution]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  change f t * g (x-t) * phase x ξ = f t * phase t ξ * (g (x-t) * phase (x-t) ξ)
  rw [show phase x ξ = phase t ξ * phase (x-t) ξ by rw [← phase_add, add_sub_cancel]]
  ring

variable (w)

private def pulseAt (i : w.u) (x : ℝ) := w.a i * box (x - w.t i)

private lemma form :
    w.primitive = fun x => ∑ i, w.pulseAt i x - conv w.density box x := by
  funext x
  rw [primitive_run]
  have e : tick (Ioc (x + -10) x) = fun t => box (x-t) := by
    funext t
    simp only [box,tick,indicator,mem_Ioc,mem_Ico]
    grind
  rw [e]; rfl

private lemma int_conv : Integrable (conv w.density box) :=
  w.short.integrable.integrable_convolution (.mul ℝ ℂ) box_short.integrable

private lemma int_pulse (i : w.u) : Integrable (w.pulseAt i) :=
  (box_short.integrable.comp_sub_right _).const_mul _

private lemma int_sum_pulse : Integrable (fun x => ∑ i, w.pulseAt i x) :=
  integrable_finsetSum _ (fun i _ => w.int_pulse i)

lemma primitive_int : Integrable w.primitive := by
  rw [w.form]; exact w.int_sum_pulse.sub w.int_conv

lemma hat_primitive (ξ : ℝ) : hat w.primitive ξ = w.FT ξ * hat box ξ := by
  rw [w.form, hat_sub w.int_sum_pulse w.int_conv,
      hat_sum (fun i _ => w.int_pulse i),
      hat_conv w.short.integrable box_short.integrable, w.FT_eq, sub_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold pulseAt
  rw [hat_const_mul, show (fun x => box (x - w.t i)) = (fun x => box (x + -w.t i)) from rfl,
      hat_add_right, neg_neg, mul_assoc]

lemma hat_primitive_cont : Continuous (hat w.primitive) := by
  rw [funext w.hat_primitive]; exact w.FT_cont.mul box_short.hat_contDiff.continuous

open Complex (I)

lemma hat_box (ξ : ℝ) : hat box ξ = ∫ t in (0:ℝ)..10, phase t ξ := by
  unfold hat box tick
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ico 0 10 <;> simp [ht]

lemma box_bound (ξ : ℝ) : ‖hat box ξ‖ ≤ 10 := by
  rw [hat_box, intervalIntegral.integral_of_le (by norm_num)]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_phase]
  rw [setIntegral_const, volume_real_Ioc, smul_eq_mul]
  norm_num

lemma box_decay (ξ : ℝ) : ‖hat box ξ‖ * |ξ| ≤ 2 := by
  have d (x) : HasDerivAt (fun t => phase t ξ) (phase x ξ * (-I * ξ)) x := by
    unfold phase
    simpa using (((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.const_mul (-I)).mul_const (ξ:ℂ)).cexp
  have e : hat box ξ * (-I * ξ) = phase 10 ξ - phase 0 ξ := by
    rw [hat_box, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (Continuous.intervalIntegrable (by unfold phase; fun_prop) ..)
  have h := norm_sub_le (phase 10 ξ) (phase 0 ξ)
  rw [← e, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_phase, norm_phase] at h
  linarith

end WindowSum
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
