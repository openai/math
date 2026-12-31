module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tents and scale choice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real Set Filter MeasureTheory
open scoped Topology

def steep (s : ℕ) := exp (log s.factorial / 3)

/-- Guard radius. -/
def reach (s : ℕ) := (steep s)^2

/-- Vertical scale. -/
def scale (s : ℕ) := (steep s)^3

lemma steep_ge (s : ℕ) : 1 ≤ steep s :=
  one_le_exp_iff.mpr (div_nonneg (log_nonneg (by exact_mod_cast s.factorial_pos)) (by norm_num))

lemma steep_pos (s : ℕ) : 0 < steep s := zero_lt_one.trans_le (steep_ge _)

lemma reach_pos (s : ℕ) : 0 < reach s := pow_pos (steep_pos s) _

lemma scale_pos (s : ℕ) : 0 < scale s := pow_pos (steep_pos s) _

lemma steep_top : Tendsto steep atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)).atTop_div_const (by norm_num))

lemma reach_top : Tendsto reach atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp steep_top

lemma scale_top : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp steep_top

lemma steep_reach (m k : ℝ) : ∀ᶠ s in atTop, m + k * steep s ≤ reach s := by
  filter_upwards [steep_top.eventually (eventually_ge_atTop (|m| + k))] with s hs
  unfold reach
  nlinarith only [mul_le_mul_of_nonneg_left hs (steep_pos s).le,
    mul_le_mul_of_nonneg_left (steep_ge s) (abs_nonneg m), le_abs_self m]

lemma reach_scale : Tendsto (fun s => reach s / scale s) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp steep_top).congr (fun s => ?_)
  unfold Function.comp reach scale
  have := steep_pos s
  field_simp

/-- Positive slope for a tent. -/
structure Rise where
  val : ℝ
  pos : 0 < val

def rise (s : ℕ) : Rise := ⟨steep s, steep_pos s⟩

lemma rise_val (s : ℕ) : (rise s).val = steep s := rfl

/-- Tent in radii. -/
def tent (s : Rise) (a b x : ℝ) :=
  max (min x (min (s.val * (x-a)) (s.val * (b-x)))) 0

@[fun_prop] lemma continuous_tent (s : Rise) (a b : ℝ) :
    Continuous (tent s a b) := by unfold tent; fun_prop

lemma tent_nonneg (s : Rise) (a b x : ℝ) : 0 ≤ tent s a b x := le_max_right ..

lemma tent_le_pos (s : Rise) (a b x : ℝ) : tent s a b x ≤ max x 0 :=
  max_le_max_right _ (min_le_left ..)

variable {s : Rise} {a b x : ℝ}

lemma tent_le (s : Rise) (a b : ℝ) (hx : 0 ≤ x) : tent s a b x ≤ x :=
  max_le (min_le_left ..) hx

lemma tent_pos (s : Rise) : 0 < tent s a b x ↔ 0 < x ∧ x ∈ Ioo a b := by
  simp [tent, mul_pos_iff_of_pos_left s.pos]

lemma tent_of_out (s : Rise) (hx : x ∉ Ioo a b) : tent s a b x = 0 :=
  le_antisymm (le_of_not_gt fun h => hx ((tent_pos s).mp h).2) (tent_nonneg ..)

lemma tent_of_nonpos (s : Rise) (a b : ℝ) (hx : x ≤ 0) : tent s a b x = 0 := by
  apply le_antisymm _ (tent_nonneg ..)
  simpa [hx] using tent_le_pos s a b x

lemma tent_full (hx : x ∈ Ioo a b) (h0 : 0 ≤ x) :
    ∀ᶠ s in atTop, tent (rise s) a b x = x := by
  filter_upwards [steep_top.eventually (eventually_ge_atTop (x/(x-a))),
    steep_top.eventually (eventually_ge_atTop (x/(b-x)))] with s hs hs'
  exact (tent_le (rise s) a b h0).antisymm <| le_max_of_le_left <| le_min le_rfl
    (le_min ((div_le_iff₀ (sub_pos.mpr hx.1)).mp hs) ((div_le_iff₀ (sub_pos.mpr hx.2)).mp hs'))

lemma tent_dilate (s : Rise) (a b x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    tent s (c*a) (c*b) (c*x) = c*tent s a b x := by
  rw [tent, tent, mul_max_of_nonneg _ _ hc, mul_zero, mul_min_of_nonneg _ _ hc,
    mul_min_of_nonneg _ _ hc, ← mul_sub c x, ← mul_sub c b,
    mul_left_comm (s.val) c, mul_left_comm (s.val) c]

lemma tent_lip_of (u : Rise) (a b x y : ℝ) {L : ℝ} (h : 1 ≤ L) (hu : u.val ≤ L) :
    |tent u a b x - tent u a b y| ≤ L * |x-y| := by
  have h₁ : |x-y| ≤ L * |x-y| := le_mul_of_one_le_left (abs_nonneg _) h
  have h₂ : |u.val * (x-a)-u.val * (y-a)| ≤ L * |x-y| := by
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos u.pos]
    gcongr
  have h₃ : |u.val * (b-x)-u.val * (b-y)| ≤ L * |x-y| := by
    rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos u.pos, abs_sub_comm]
    gcongr
  have h₄ : |(0:ℝ)-0| ≤ L * |x-y| := by
    have : 0 ≤ L := zero_le_one.trans h
    simp; positivity
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h₁
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h₂ h₃)))) h₄)

lemma tent_lip (s : ℕ) (a b x y : ℝ) :
    |tent (rise s) a b x - tent (rise s) a b y| ≤ steep s * |x-y| :=
  tent_lip_of _ _ _ _ _ (steep_ge s) le_rfl

/-- Relative occupancy at log frequency. -/
def latch (s : Rise) (a b u : ℝ) := exp u * tent s a b (exp (-u))

@[fun_prop] lemma continuous_latch (s : Rise) (a b : ℝ) :
    Continuous (latch s a b) := by unfold latch; fun_prop

lemma latch_nonneg (s : Rise) (a b u : ℝ) : 0 ≤ latch s a b u :=
  mul_nonneg (exp_pos _).le (tent_nonneg ..)

lemma latch_le (s : Rise) (a b u : ℝ) : latch s a b u ≤ 1 :=
  (mul_le_mul_of_nonneg_left (tent_le s a b (exp_pos _).le) (exp_pos _).le).trans
    (by rw [← exp_add, add_neg_cancel, exp_zero])

lemma latch_r (s : Rise) (a b x : ℝ) :
    max x 0 * latch s a b (-log x) = tent s a b x := by
  rcases le_or_gt x 0 with h|h
  · rw [max_eq_right h, zero_mul, tent_of_nonpos _ _ _ h]
  · rw [max_eq_left h.le, latch, neg_neg, exp_neg, exp_log h, mul_inv_cancel_left₀ h.ne']

lemma latch_pos (s : Rise) (ha : 0<a) (hb : 0<b) :
    0 < latch s a b x ↔ x ∈ Ioo (-log b) (-log a) := by
  rw [latch, mul_pos_iff_of_pos_left (exp_pos _), tent_pos, and_iff_right (exp_pos _),
    mem_Ioo, ← log_lt_iff_lt_exp ha, ← lt_log_iff_exp_lt hb, mem_Ioo]
  grind

lemma latch_eq_zero (s : Rise) (ha : 0<a) (hb : 0<b) (hx : x ∉ Ioo (-log b) (-log a)) :
    latch s a b x = 0 :=
  (le_of_not_gt (fun h => hx ((latch_pos s ha hb).mp h))).antisymm (latch_nonneg ..)

lemma latch_full (ha : 0<a) (hb : 0<b) (hx : x ∈ Ioo (-log b) (-log a)) :
    ∀ᶠ s in atTop, latch (rise s) a b x = 1 := by
  have hg : exp (-x) ∈ Ioo a b :=
    ⟨(log_lt_iff_lt_exp ha).mp (by linarith [hx.2]),
      (lt_log_iff_exp_lt hb).mp (by linarith [hx.1])⟩
  filter_upwards [tent_full hg (exp_pos _).le] with s hs
  rw [latch, hs, ← exp_add, add_neg_cancel, exp_zero]


lemma tendsto_latch (ha : 0<a) (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun s => ∫ u in Ioc (-log b) (-log a), f (latch (rise s) a b u))
      atTop (𝓝 (log (b/a) * f 1)) := by
  have hb : 0 < b := ha.trans_le hab
  have e : (∫ _ : ℝ in Ioc (-log b) (-log a), f 1) = log (b/a) * f 1 := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (neg_le_neg (log_le_log ha hab)),
      smul_eq_mul, log_div hb.ne' ha.ne']
    ring
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  rw [← e]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun s => by fun_prop)
    (integrable_const C) (fun s => Eventually.of_forall fun u =>
      hC _ ⟨latch_nonneg .., latch_le ..⟩) ?_
  have : ∀ᵐ u ∂volume.restrict (Ioc (-log b) (-log a)), u ∈ Ioo (-log b) (-log a) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [this] with u hu
  exact tendsto_const_nhds.congr' ((latch_full ha hb hu).mono fun _ h => congrArg f h.symm)

lemma tendsto_latch_ext (ha : 0<a) (hab : a ≤ b) {c d : ℝ}
    (hc : c ≤ -log b) (hd : -log a ≤ d)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun s => ∫ u in Ioc c d, f (latch (rise s) a b u)) atTop
      (𝓝 ((d-c) * f 0 + log (b/a) * (f 1 - f 0))) := by
  have hcd := hc.trans ((neg_le_neg (log_le_log ha hab)).trans hd)
  refine (tendsto_const_nhds.add (tendsto_latch ha hab (show Continuous (fun x => f x - f 0) from hf.sub continuous_const))).congr (fun s => ?_)
  have he : (∫ u in Ioc c d, f (latch (rise s) a b u) - f 0) =
      ∫ u in Ioc (-log b) (-log a), f (latch (rise s) a b u) - f 0 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc hc hd) ?_
    intro u hu
    rw [latch_eq_zero (rise s) ha (ha.trans_le hab) (fun h => hu.2 (Ioo_subset_Ioc_self h)), sub_self]
  have hi : IntegrableOn (fun u => f (latch (rise s) a b u)) (Ioc c d) :=
    (hf.comp (continuous_latch (rise s) a b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← he, integral_sub hi (integrable_const _), setIntegral_const,
    Real.volume_real_Ioc_of_le hcd, smul_eq_mul]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
