module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Set Complex Filter MeasureTheory
open scoped Real Topology

/-- Positive orientation when `a < b`, `c < d`. -/
def rectIntegral (a b c d : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + I * c)) - (∫ x : ℝ in a..b, f (x + I * d)) +
    I * (∫ y : ℝ in c..d, f (b + I * y)) - I * (∫ y : ℝ in c..d, f (a + I * y))

variable {a b c d : ℝ} {f g : ℂ → ℂ} {w : ℂ}

lemma rectIntegral_zero
    (hf : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)) :
    rectIntegral a b c d f = 0 := by
  simpa only [rectIntegral, mul_comm I, smul_eq_mul] using
    integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, c⟩ ⟨b, d⟩ hf

private lemma path_log {p : ℂ → ℂ} {k : ℂ} (hp : ∀ z, HasDerivAt p k z)
    (h : ∀ x : ℝ, p x ∈ slitPlane) :
    k * (∫ x : ℝ in a..b, (p x)⁻¹) = log (p b) - log (p a) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ log (p x))
  · intro x _
    rw [← div_eq_mul_inv]
    exact ((hp _).clog (h x)).comp_ofReal
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul ((continuous_iff_continuousAt.2 (fun z ↦ (hp z).continuousAt)
      |>.comp continuous_ofReal).inv₀ fun x ↦ slitPlane_ne_zero (h x))

private lemma log_neg_top {z : ℂ} (hz : 0 < z.im) : log (-z) = log z - π * I := by
  unfold log
  rw [norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hz, ofReal_sub]
  ring

private lemma log_neg_bot {z : ℂ} (hz : z.im < 0) : log (-z) = log z + π * I := by
  unfold log
  rw [norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hz, ofReal_add]
  ring

lemma rectIntegral_inv (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo c d) :
    rectIntegral a b c d (fun z ↦ (z - w)⁻¹) = 2 * π * I := by
  have hor (y : ℝ) (hy : y ≠ w.im) :
      (∫ x : ℝ in a..b, (x + I * y - w)⁻¹) = log (b + I * y - w) - log (a + I * y - w) := by
    simpa only [one_mul] using path_log (a := a) (b := b)
      (p := fun z ↦ z + I * y - w) (fun z ↦ ((hasDerivAt_id' z).add_const _).sub_const _)
      (fun x ↦ Or.inr (by simpa [sub_eq_zero]))
  have right := path_log (a := c) (b := d) (p := fun z ↦ b + I * z - w) (k := I)
    (fun z ↦ by simpa using (((hasDerivAt_id' z).const_mul I).const_add (b : ℂ)).sub_const w)
    (fun y ↦ Or.inl (by simpa using sub_pos.2 hre.2))
  have left := path_log (a := c) (b := d) (p := fun z ↦ -(a + I * z - w)) (k := -I)
    (fun z ↦ by
      simpa only [mul_one] using!
        ((((hasDerivAt_id' z).const_mul I).const_add (a : ℂ)).sub_const w).neg)
    (fun y ↦ Or.inl (by simpa using hre.1))
  simp only [inv_neg, intervalIntegral.integral_neg, neg_mul_neg] at left
  rw [rectIntegral, hor _ him.1.ne, hor _ him.2.ne', right, left,
    log_neg_top (by simpa using him.2), log_neg_bot (by simpa using him.1)]
  ring

/-- Support of the four paths. -/
def rectBoundary (a b c d : ℝ) : Set ℂ :=
  (uIcc a b ×ℂ ({c, d} : Set ℝ)) ∪ (({a, b} : Set ℝ) ×ℂ uIcc c d)

lemma rectBoundary_subset (hab : a ≤ b) (hcd : c ≤ d) :
    rectBoundary a b c d ⊆ Icc a b ×ℂ Icc c d := by
  rw [rectBoundary, uIcc_of_le hab, uIcc_of_le hcd]
  rintro z (⟨h, h'⟩ | ⟨h', h⟩)
  · refine ⟨h, ?_⟩
    rcases (show z.im = c ∨ z.im = d from h') with h1 | h1 <;> simp [h1, hcd]
  · refine ⟨?_, h⟩
    rcases (show z.re = a ∨ z.re = b from h') with h1 | h1 <;> simp [h1, hab]

lemma notMem_rectBoundary (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo c d) :
    w ∉ rectBoundary a b c d := by
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact (show w.im = c ∨ w.im = d from h).elim him.1.ne' him.2.ne
  · exact (show w.re = a ∨ w.re = b from h).elim hre.1.ne' hre.2.ne

lemma mem_rectBoundary_horiz {x y : ℝ} (hx : x ∈ uIcc a b) (hy : y = c ∨ y = d) :
    x + I * y ∈ rectBoundary a b c d := by
  exact Or.inl ⟨by simpa, by simpa⟩

lemma mem_rectBoundary_vert {x y : ℝ} (hx : x = a ∨ x = b) (hy : y ∈ uIcc c d) :
    x + I * y ∈ rectBoundary a b c d := by
  exact Or.inr ⟨by simpa, by simpa⟩

lemma rectIntegral_congr (h : EqOn f g (rectBoundary a b c d)) :
    rectIntegral a b c d f = rectIntegral a b c d g := by
  have hh y (hy : y = c ∨ y = d) :
      (∫ x : ℝ in a..b, f (x + I * y)) = ∫ x : ℝ in a..b, g (x + I * y) :=
    intervalIntegral.integral_congr (fun _ hx ↦ h (mem_rectBoundary_horiz hx hy))
  have hv x (hx : x = a ∨ x = b) :
      (∫ y : ℝ in c..d, f (x + I * y)) = ∫ y : ℝ in c..d, g (x + I * y) :=
    intervalIntegral.integral_congr (fun _ hy ↦ h (mem_rectBoundary_vert hx hy))
  rw [rectIntegral, rectIntegral, hh _ (.inl rfl), hh _ (.inr rfl),
    hv _ (.inl rfl), hv _ (.inr rfl)]

lemma rectIntegral_const_mul (C : ℂ) :
    rectIntegral a b c d (fun z ↦ C * f z) = C * rectIntegral a b c d f := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_add (hf : ContinuousOn f (rectBoundary a b c d))
    (hg : ContinuousOn g (rectBoundary a b c d)) :
    rectIntegral a b c d (fun z ↦ f z + g z) = rectIntegral a b c d f + rectIntegral a b c d g := by
  have hh {f : ℂ → ℂ} (hf : ContinuousOn f (rectBoundary a b c d)) (y : ℝ) (hy : y = c ∨ y = d) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + I * y)) volume a b :=
    (hf.comp' (by fun_prop) (fun _ hx ↦ mem_rectBoundary_horiz hx hy)).intervalIntegrable
  have hv {f : ℂ → ℂ} (hf : ContinuousOn f (rectBoundary a b c d)) (x : ℝ) (hx : x = a ∨ x = b) :
      IntervalIntegrable (fun y : ℝ ↦ f (x + I * y)) volume c d :=
    (hf.comp' (by fun_prop) (fun _ hy ↦ mem_rectBoundary_vert hx hy)).intervalIntegrable
  unfold rectIntegral
  rw [intervalIntegral.integral_add (hh hf _ (.inl rfl)) (hh hg _ (.inl rfl)),
    intervalIntegral.integral_add (hh hf _ (.inr rfl)) (hh hg _ (.inr rfl)),
    intervalIntegral.integral_add (hv hf _ (.inl rfl)) (hv hg _ (.inl rfl)),
    intervalIntegral.integral_add (hv hf _ (.inr rfl)) (hv hg _ (.inr rfl))]
  ring

/-- Cauchy integral formula on a rectangle. -/
lemma rectIntegral_cauchy (hre : w.re ∈ Ioo a b) (him : w.im ∈ Ioo c d)
    (hf : DifferentiableOn ℂ f (Icc a b ×ℂ Icc c d)) :
    rectIntegral a b c d (fun z ↦ f z / (z - w)) = 2 * π * I * f w := by
  have hab := (hre.1.trans hre.2).le
  have hcd := (him.1.trans him.2).le
  have hmem : (Icc a b ×ℂ Icc c d) ∈ 𝓝 w :=
    inter_mem (continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds hre.1 hre.2))
      (continuous_im.continuousAt.preimage_mem_nhds (Icc_mem_nhds him.1 him.2))
  have hd := (differentiableOn_dslope hmem).mpr hf
  have hne : ∀ z ∈ rectBoundary a b c d, z ≠ w :=
    fun _ hz ↦ ne_of_mem_of_not_mem hz (notMem_rectBoundary hre him)
  have hsplit : EqOn (fun z ↦ f z / (z - w)) (fun z ↦ dslope f w z + f w * (z - w)⁻¹)
      (rectBoundary a b c d) := by
    intro z hz
    dsimp
    rw [dslope_of_ne _ (hne _ hz), slope_def_field]
    ring
  rw [rectIntegral_congr hsplit, rectIntegral_add,
    rectIntegral_zero (by rw [uIcc_of_le hab, uIcc_of_le hcd]; exact hd),
    rectIntegral_const_mul, rectIntegral_inv hre him]
  · ring
  · exact hd.continuousOn.mono (rectBoundary_subset hab hcd)
  · exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ hz ↦ sub_ne_zero.mpr (hne _ hz)))

lemma norm_rectIntegral_le {M : ℝ} (hf : ∀ z ∈ rectBoundary a b c d, ‖f z‖ ≤ M) :
    ‖rectIntegral a b c d f‖ ≤ M * (2 * (|b - a| + |d - c|)) := by
  have hh y (hy : y = c ∨ y = d) :
      ‖∫ x : ℝ in a..b, f (x + I * y)‖ ≤ M * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun _ hx ↦
      hf _ (mem_rectBoundary_horiz (uIoc_subset_uIcc hx) hy)
  have hv x (hx : x = a ∨ x = b) :
      ‖I * ∫ y : ℝ in c..d, f (x + I * y)‖ ≤ M * |d - c| := by
    rw [norm_mul, norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ hy ↦
      hf _ (mem_rectBoundary_vert hx (uIoc_subset_uIcc hy))
  unfold rectIntegral
  calc
    _ ≤ M * |b - a| + M * |b - a| + M * |d - c| + M * |d - c| :=
      (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
        (add_le_add ((norm_sub_le ..).trans (add_le_add (hh _ (.inl rfl)) (hh _ (.inr rfl))))
          (hv _ (.inr rfl)))) (hv _ (.inl rfl)))
    _ = _ := by ring

lemma tendsto_rectIntegral (ha : Integrable (fun y : ℝ ↦ f (a + I * y)))
    (hb : Integrable (fun y : ℝ ↦ f (b + I * y)))
    (h : ∀ ε > (0 : ℝ), ∃ Y : ℝ, ∀ x ∈ uIcc a b, ∀ y : ℝ, Y ≤ |y| → ‖f (x + I * y)‖ ≤ ε) :
    Tendsto (fun t : ℝ ↦ rectIntegral a b (-t) t f) atTop
      (𝓝 (I * ((∫ y : ℝ, f (b + I * y)) - ∫ y : ℝ, f (a + I * y)))) := by
  have hh (u : ℝ → ℝ) (hu : ∀ t : ℝ, |u t| = |t|) :
      Tendsto (fun t : ℝ ↦ ∫ x : ℝ in a..b, f (x + I * u t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨Y, hY⟩ := h (ε / (|b - a| + 1)) (by positivity)
    filter_upwards [eventually_ge_atTop Y] with t ht
    rw [dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun _ hx ↦ hY _ (uIoc_subset_uIcc hx) _ (by rw [hu]; exact ht.trans (le_abs_self t)))) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  have va := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have vb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  simpa only [sub_zero, zero_add, mul_sub] using!
    (((hh _ abs_neg).sub (hh id fun _ ↦ rfl)).add (vb.const_mul I)).sub (va.const_mul I)

lemma vertical_shift (hf : DifferentiableOn ℂ f {z | z.re ∈ uIcc a b})
    (ha : Integrable (fun y : ℝ ↦ f (a + I * y)))
    (hb : Integrable (fun y : ℝ ↦ f (b + I * y)))
    (h : ∀ ε > (0 : ℝ), ∃ Y : ℝ, ∀ x ∈ uIcc a b, ∀ y : ℝ, Y ≤ |y| → ‖f (x + I * y)‖ ≤ ε) :
    (∫ y : ℝ, f (a + I * y)) = ∫ y : ℝ, f (b + I * y) := by
  have h0 : Tendsto (fun t : ℝ ↦ rectIntegral a b (-t) t f) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun _ ↦ (rectIntegral_zero (hf.mono fun _ hz ↦ hz.1)).symm
  have he := tendsto_nhds_unique (tendsto_rectIntegral ha hb h) h0
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left I_ne_zero)).symm

lemma integrable_vertical_div (hw : w.re ≠ a) (ha : Integrable (fun y : ℝ ↦ f (a + I * y))) :
    Integrable (fun y : ℝ ↦ f (a + I * y) / (a + I * y - w)) := by
  refine (ha.norm.div_const |a - w.re|).mono'
    ((ha.aemeasurable.div (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr hw.symm))
    (by simpa using abs_re_le_norm (a + I * y - w))

lemma vertical_cauchy (hw : w.re ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f {z | z.re ∈ Icc a b})
    (ha : Integrable (fun y : ℝ ↦ f (a + I * y)))
    (hb : Integrable (fun y : ℝ ↦ f (b + I * y)))
    (h : ∃ C : ℝ, ∀ z, z.re ∈ Icc a b → ‖f z‖ ≤ C) :
    (∫ y : ℝ, f (b + I * y) / (b + I * y - w)) -
      (∫ y : ℝ, f (a + I * y) / (a + I * y - w)) = 2 * π * f w := by
  apply mul_left_cancel₀ I_ne_zero
  refine tendsto_nhds_unique (tendsto_rectIntegral (a := a) (b := b) (f := fun z ↦ f z / (z - w))
    (integrable_vertical_div hw.1.ne' ha) (integrable_vertical_div hw.2.ne hb) ?_) ?_
  · obtain ⟨C, hC⟩ := h
    intro ε he
    refine ⟨(|C| + 1) / ε + |w.im|, ?_⟩
    rw [uIcc_of_le (hw.1.trans hw.2).le]
    intro x hx y hy
    have hlo : (|C| + 1) / ε ≤ ‖x + I * y - w‖ := calc
      _ ≤ |y| - |w.im| := by linarith
      _ ≤ |y - w.im| := abs_sub_abs_le_abs_sub ..
      _ ≤ _ := by simpa using abs_im_le_norm (x + I * y - w)
    rw [norm_div, div_le_iff₀ ((by positivity : (0 : ℝ) < (|C| + 1) / ε).trans_le hlo)]
    exact (hC _ (by simpa)).trans ((le_abs_self C).trans
      ((le_add_of_nonneg_right zero_le_one).trans (by rwa [mul_comm, ← div_le_iff₀ he])))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop |w.im|] with t ht
    rw [rectIntegral_cauchy hw (abs_lt.mp ht) (hf.mono fun _ hz ↦ hz.1)]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
