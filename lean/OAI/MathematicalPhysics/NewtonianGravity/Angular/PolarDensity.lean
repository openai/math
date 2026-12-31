module

public import OAI.MathematicalPhysics.NewtonianGravity.Polar

/-!
# Bounds for the angular density and its self-convolution (Paper I §2.2)

Translation-uniform estimates by radial comparison, then box bounds for
one mode using the exact formula, two using convolution, and finally many
using product structure. Constants explicit for convenience.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Angular

open scoped ENNReal RealInnerProductSpace
open MeasureTheory

variable {d : ℕ} (hd : d = 2 ∨ d = 3)

open Set

section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

open Metric

/-! A simpler substitute for Cauchy–Schwarz with the same scaling:
for radially decreasing kernels, split by which argument is smaller. -/

lemma radial_pair_bound {g h : V d → ℝ≥0∞}
    (hg : ∀ x y, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (hh : ∀ x y, ‖x‖ ≤ ‖y‖ → h y ≤ h x)
    (hm : Measurable (fun x => g x * h x)) (z : V d) :
    ∫⁻ x, g x * h (z - x) ≤ 2 * ∫⁻ x, g x * h x := by
  calc
    _ ≤ ∫⁻ x, g x * h x + g (z - x) * h (z - x) := by
      refine lintegral_mono (fun x => ?_)
      rcases le_total ‖x‖ ‖z - x‖ with he | he
      · exact le_add_right (mul_le_mul_right (hh _ _ he) _)
      · exact le_add_left (mul_le_mul_left (hg _ _ he) _)
    _ = _ := by
      let : (volume : Measure (V d)).IsNegInvariant :=
        ⟨(LinearIsometryEquiv.neg ℝ (E := V d)).measurePreserving.map_eq⟩
      rw [lintegral_add_left hm, lintegral_sub_left_eq_self (fun x => g x * h x), two_mul]

lemma radial_ball_indicator {g : V d → ℝ≥0∞} (hg : ∀ x y, ‖x‖ ≤ ‖y‖ → g y ≤ g x)
    (R : ℝ) (x y) (h : ‖x‖ ≤ ‖y‖) :
    (closedBall 0 R).indicator g y ≤ (closedBall 0 R).indicator g x := by
  by_cases hy : y ∈ closedBall 0 R
  · have hx : x ∈ closedBall 0 R :=
      mem_closedBall_zero_iff.mpr (h.trans (mem_closedBall_zero_iff.mp hy))
    rw [indicator_of_mem hy, indicator_of_mem hx]
    exact hg _ _ h
  · rw [indicator_of_notMem hy]
    exact zero_le

lemma lintegral_ball_invNormPow [NeZero d] {m n : ℕ} (h : m + n = d - 1)
    (R : ℝ) :
    ∫⁻ x : V d in closedBall 0 R, (ENNReal.ofReal ‖x‖)⁻¹ ^ m ≤
      ENNReal.ofReal R ^ (n + 1) * surface d univ := by
  let f := (closedBall (0 : V d) R).indicator (1 : V d → ℝ≥0∞)
  have hm : Measurable f := measurable_one.indicator measurableSet_closedBall
  rw [← lintegral_indicator measurableSet_closedBall]
  have eq (x : V d) :
      (closedBall 0 R).indicator (fun x => (ENNReal.ofReal ‖x‖)⁻¹ ^ m) x =
        (ENNReal.ofReal ‖x‖)⁻¹ ^ m * f x := by
    by_cases hx : x ∈ closedBall 0 R <;> simp [f, hx]
  rw [lintegral_congr eq, lintegral_invNormPow h hm, ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [surface_unit d] with a ha
  calc
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), (Iic R).indicator (fun _ => ENNReal.ofReal R ^ n) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      unfold f
      by_cases hx : r • a ∈ closedBall 0 R
      · have hr' := mem_closedBall_zero_iff.mp hx
        rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_pos hr] at hr'
        rw [indicator_of_mem hx, Pi.one_apply, mul_one,
          indicator_of_mem (show r ∈ Iic R from hr')]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hr') _
      · rw [indicator_of_notMem hx, mul_zero]
        exact zero_le
    _ = _ := by
      rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
        setLIntegral_const, Real.volume_Ioc, sub_zero, pow_succ]

@[expose] def weight (d : ℕ) (l : Biv d) : ℝ≥0∞ := (ENNReal.ofReal ‖l‖)⁻¹ ^ (d - 2)

lemma measurable_weight : Measurable (weight d) := measurable_norm.ennreal_ofReal.inv.pow_const _

lemma radial_weight (x y : Biv d) (h : ‖x‖ ≤ ‖y‖) :
    weight d y ≤ weight d x :=
  pow_le_pow_left' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal h)) _

section
include hd

lemma angMeasure_eq : angMeasure d = volume.withDensity (weight d) := by
  rcases hd with rfl | rfl
  · have eq : weight 2 = 1 := funext (fun x => pow_zero _)
    rw [eq, angMeasure_two]
    simp
  · have eq : weight 3 = fun l => (ENNReal.ofReal ‖l‖)⁻¹ :=
      funext (fun x => pow_one _)
    rw [eq, angMeasure_three]

lemma lintegral_angMeasure {f : Biv d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ l, f l ∂angMeasure d = ∫⁻ l, weight d l * f l := by
  rw [angMeasure_eq hd]
  exact lintegral_withDensity_eq_lintegral_mul _ measurable_weight hf

lemma angMeasure_closedBall_zero (R : ℝ) :
    angMeasure d (closedBall 0 R) ≤
      ENNReal.ofReal R ^ (d - 1) * surface (bivDim d) univ := by
  let : NeZero (bivDim d) := ⟨by rcases hd with rfl | rfl <;> decide⟩
  rw [angMeasure_eq hd, withDensity_apply _ measurableSet_closedBall,
    show d - 1 = d - 2 + 1 by omega]
  exact lintegral_ball_invNormPow (m := d - 2) (by rcases hd with rfl | rfl <;> rfl) R

lemma angMeasure_closedBall (z : Biv d) (R : ℝ) :
    angMeasure d (closedBall z R) ≤ 2 * angMeasure d (closedBall 0 R) := by
  let b := (closedBall (0 : Biv d) R).indicator (1 : Biv d → ℝ≥0∞)
  have hm : Measurable (1 : Biv d → ℝ≥0∞) := measurable_one
  rw [← lintegral_indicator_one measurableSet_closedBall,
    lintegral_angMeasure hd (hm.indicator measurableSet_closedBall),
    ← lintegral_indicator_one measurableSet_closedBall,
    lintegral_angMeasure hd (hm.indicator measurableSet_closedBall)]
  have hr : ∀ x y, ‖x‖ ≤ ‖y‖ → b y ≤ b x :=
    radial_ball_indicator (fun _ _ _ => le_rfl) R
  refine le_trans (le_of_eq (lintegral_congr (fun x => ?_)))
    (radial_pair_bound radial_weight hr
      (measurable_weight.mul (hm.indicator measurableSet_closedBall)) z)
  simp only [b, indicator, mem_closedBall, dist_comm x z, dist_eq_norm, sub_zero, Pi.one_apply]

end

instance (d : ℕ) : IsLocallyFiniteMeasure (angMeasure d) := by
  by_cases hd : d = 2 ∨ d = 3
  · refine ⟨fun x => ⟨closedBall x 1, closedBall_mem_nhds _ one_pos,
      (angMeasure_closedBall hd x 1).trans_lt ?_⟩⟩
    refine ENNReal.mul_lt_top (by simp) ((angMeasure_closedBall_zero hd _).trans_lt ?_)
    rw [ENNReal.ofReal_one, one_pow, one_mul]
    exact measure_lt_top _ _
  · rw [angMeasure, ite_eq_right (fun h => hd (.inr h))]
    infer_instance

section
include hd

lemma lintegral_ball_weight_sq (R : ℝ) :
    ∫⁻ x in closedBall 0 R, weight d x ^ 2 ≤
      ENNReal.ofReal R * surface (bivDim d) univ := by
  let : NeZero (bivDim d) := ⟨by rcases hd with rfl | rfl <;> decide⟩
  have h : (d - 2) * 2 + 0 = bivDim d - 1 := by rcases hd with rfl | rfl <;> rfl
  simpa only [weight, ← pow_mul, zero_add, pow_one] using lintegral_ball_invNormPow h R

lemma angMeasure_overlap (R : ℝ) (z : Biv d) :
    ∫⁻ x in closedBall 0 R, weight d (z - x) ∂angMeasure d ≤
      2 * (ENNReal.ofReal R * surface (bivDim d) univ) := by
  have hm : Measurable (fun x => weight d (z - x)) :=
    measurable_weight.comp (measurable_const.sub measurable_id')
  rw [angMeasure_eq hd,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_weight hm measurableSet_closedBall]
  refine le_trans ?_ (mul_le_mul_right (lintegral_ball_weight_sq hd R) _)
  simp only [Pi.mul_apply, ← lintegral_indicator measurableSet_closedBall, sq, indicator_mul_left]
  exact radial_pair_bound (radial_ball_indicator radial_weight _) radial_weight
    ((measurable_weight.indicator measurableSet_closedBall).mul measurable_weight) z

lemma angMeasure_translate {f : Biv d → ℝ≥0∞} (hf : Measurable f) (x : Biv d) :
    ∫⁻ y, f (x + y) ∂angMeasure d = ∫⁻ z, weight d (z - x) * f z := by
  have hm : Measurable (fun y => f (x + y)) := hf.comp (measurable_const.add measurable_id')
  rw [lintegral_angMeasure hd hm]
  refine Eq.trans (lintegral_congr (fun y => ?_)) (lintegral_add_left_eq_self _ x)
  rw [add_sub_cancel_left]

lemma angMeasure_double {f : Biv d → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    ∫⁻ x in closedBall 0 R, ∫⁻ y, f (x + y) ∂angMeasure d ∂angMeasure d ≤
      2 * (ENNReal.ofReal R * surface (bivDim d) univ) * ∫⁻ z, f z := by
  rw [lintegral_congr (angMeasure_translate hd hf), lintegral_lintegral_swap,
    ← lintegral_const_mul _ hf]
  · refine lintegral_mono (fun z => ?_)
    have hm : Measurable (fun x => weight d (z - x)) :=
      measurable_weight.comp (measurable_const.sub measurable_id')
    rw [lintegral_mul_const _ hm]
    exact mul_le_mul_left (angMeasure_overlap hd R z) _
  · exact ((measurable_weight.fun_comp (measurable_snd.sub measurable_fst)).mul
      (hf.fun_comp measurable_snd)).aemeasurable

omit hd in
lemma measure_le_of_integrals {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : ∀ f : α → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν) : μ ≤ ν := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one (μ := ν) hs]
  exact h _ (measurable_one.indicator hs)

lemma angMeasure_conv (R : ℝ) :
    ((angMeasure d).restrict (closedBall 0 R)).conv (angMeasure d) ≤
      (2 * (ENNReal.ofReal R * surface (bivDim d) univ)) • volume := by
  refine measure_le_of_integrals (fun f hf => ?_)
  rw [Measure.lintegral_conv hf, lintegral_smul_measure]
  exact angMeasure_double hd hf R

omit hd in
private lemma lintegral_four {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {a : Measure α} {b : Measure β} {c : Measure γ} {d : Measure δ}
    [SFinite b] [SFinite c] [SFinite d]
    {f : α × β × γ × δ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂a.prod (b.prod (c.prod d)) =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, f (x, y, z, w) ∂d ∂c ∂b ∂a := by
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr (fun x => ?_)
  have hx : Measurable (fun q => f (x, q)) := hf.comp (measurable_const.prodMk measurable_id')
  rw [lintegral_prod _ hx.aemeasurable]
  refine lintegral_congr (fun y => ?_)
  have hy : Measurable (fun q => f (x, y, q)) := hx.comp (measurable_const.prodMk measurable_id')
  exact lintegral_prod _ hy.aemeasurable

theorem measurePreserving_polar :
    MeasurePreserving (fun p => polar p.1 p.2.1 p.2.2.1 p.2.2.2)
      ((angMeasure d).prod (circle.prod ((volume.restrict (Ioi 0)).prod volume))) volume := by
  have hm : Measurable (fun p : Biv d × V 2 × ℝ × ℝ => polar p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_polar hd measurable_fst measurable_snd.fst measurable_snd.snd.fst
      measurable_snd.snd.snd
  refine ⟨hm, (Measure.ext_iff_lintegral _).mpr (fun f hf => ?_)⟩
  rw [lintegral_map hf hm, lintegral_four (hf.fun_comp hm)]
  exact (lintegral_polar hd hf).symm

end

/-! ## One mode -/

@[expose] def mode (p : V d × V d) : Biv d := wedge p.1 p.2

lemma measurable_mode : Measurable (@mode d) :=
  ((wedge.continuous.comp continuous_fst).clm_apply continuous_snd).measurable

@[expose] def box (d : ℕ) (R S : ℝ) : Set (V d × V d) :=
  closedBall 0 R ×ˢ closedBall 0 S

variable {R S : ℝ}

lemma measurableSet_box : MeasurableSet (box d R S) :=
  measurableSet_closedBall.prod measurableSet_closedBall

lemma mem_box {p : V d × V d} :
    p ∈ box d R S ↔ ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ S :=
  and_congr mem_closedBall_zero_iff mem_closedBall_zero_iff

lemma norm_mode_le {p : V d × V d} (hp : p ∈ box d R S) : ‖mode p‖ ≤ R * S := by
  obtain ⟨h₁, h₂⟩ := mem_box.mp hp
  exact (norm_wedge_le ..).trans (mul_le_mul h₁ h₂ (norm_nonneg _)
    ((norm_nonneg _).trans h₁))

@[expose] def boxConst (d : ℕ) : ℝ≥0∞ := (volume (closedBall (0 : V d) 1)) ^ 2

@[expose] def oneConst : ℝ≥0∞ := circle univ * 2

lemma boxConst_lt_top : boxConst d < ∞ := ENNReal.pow_lt_top measure_closedBall_lt_top

lemma oneConst_lt_top : oneConst < ∞ := ENNReal.mul_lt_top (measure_lt_top _ _) (by simp)

lemma volume_box (hR : 0 ≤ R) (hS : 0 ≤ S) :
    volume (box d R S) = boxConst d * ENNReal.ofReal (R * S) ^ d := by
  have hr : Module.finrank ℝ (V d) = d := by simp
  change (volume.prod volume) _ = _
  rw [box, Measure.prod_prod, Measure.addHaar_closedBall' _ _ hR,
    Measure.addHaar_closedBall' _ _ hS, ENNReal.ofReal_pow hR, ENNReal.ofReal_pow hS,
    hr, boxConst, sq, ENNReal.ofReal_mul hR, mul_pow, mul_mul_mul_comm, mul_comm]

private lemma rectangle {f : ℝ → ℝ → ℝ≥0∞} {a : ℝ≥0∞} (hR : 0 ≤ R)
    (ha : ∀ r, 0 < r → ∀ s, f r s ≠ 0 → r ≤ R ∧ |s| ≤ S ∧ f r s ≤ a) :
    ∫⁻ r in Ioi 0, ∫⁻ s, f r s ≤ a * (2 * ENNReal.ofReal (R * S)) := by
  let b := (Iic R).indicator (fun _ => a)
  calc
    _ ≤ ∫⁻ r in Ioi 0, ∫⁻ s, (Icc (-S) S).indicator (fun _ => b r) s := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      refine lintegral_mono (fun s => ?_)
      by_cases h : f r s = 0
      · rw [h]; exact zero_le
      obtain ⟨hr', hs, hf⟩ := ha r hr s h
      unfold b
      rw [indicator_of_mem (show s ∈ Icc (-S) S from abs_le.mp hs),
        indicator_of_mem (show r ∈ Iic R from hr')]
      exact hf
    _ = _ := by
      simp only [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      have hm : Measurable b := measurable_const.indicator measurableSet_Iic
      rw [lintegral_mul_const _ hm]
      unfold b
      rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic, setLIntegral_const,
        Real.volume_Ioc, sub_zero, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hR,
        ENNReal.ofReal_ofNat, mul_assoc, mul_left_comm _ (2 : ℝ≥0∞)]

section
include hd

private lemma rectangle_polar (hR : 0 ≤ R) (f : Biv d → ℝ≥0∞)
    (l : Biv d) (e : V 2) (he : ‖e‖ = 1) :
    ∫⁻ r in Ioi 0, ∫⁻ s, (box d R S).indicator (fun p => f (mode p)) (polar l e r s) ≤
      (closedBall 0 (R * S)).indicator f l * (2 * ENNReal.ofReal (R * S)) := by
  refine rectangle hR (fun r hr s h => ?_)
  have hp : polar l e r s ∈ box d R S := by
    by_contra h'
    exact h (indicator_of_notMem h' _)
  have hw : mode (polar l e r s) = l := wedge_polar hd l he hr s
  have hn := norm_mode_le hp
  rw [hw] at hn
  obtain ⟨hr', hs⟩ := mem_box.mp hp
  rw [norm_polar_fst hd l he hr] at hr'
  refine ⟨hr', (abs_le_norm_polar_snd hd l he r s).trans hs, ?_⟩
  rw [indicator_of_mem hp, hw, indicator_of_mem (mem_closedBall_zero_iff.mpr hn)]

lemma one_mode (hR : 0 ≤ R) (S : ℝ) {f : Biv d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in box d R S, f (mode p) ≤
      (oneConst * ENNReal.ofReal (R * S)) *
        ∫⁻ l in closedBall 0 (R * S), f l ∂angMeasure d := by
  rw [← lintegral_indicator measurableSet_box,
    lintegral_polar hd ((hf.fun_comp measurable_mode).indicator measurableSet_box),
    ← lintegral_indicator measurableSet_closedBall,
    ← lintegral_const_mul _ (hf.indicator measurableSet_closedBall)]
  refine lintegral_mono (fun l => ?_)
  calc
    _ ≤ ∫⁻ _e, (closedBall 0 (R * S)).indicator f l *
        (2 * ENNReal.ofReal (R * S)) ∂circle :=
      lintegral_mono_ae (circle_unit.mono (rectangle_polar hd hR f l))
    _ = _ := by rw [lintegral_const, oneConst]; ac_rfl

lemma mode_measure_le (hR : 0 ≤ R) (S : ℝ) :
    (volume.restrict (box d R S)).map mode ≤
      (oneConst * ENNReal.ofReal (R * S)) •
        (angMeasure d).restrict (closedBall 0 (R * S)) := by
  refine measure_le_of_integrals (fun f hf => ?_)
  rw [lintegral_map hf measurable_mode, lintegral_smul_measure]
  exact one_mode hd hR S hf

end

/-! ## Two modes -/

@[expose] def twoConst (d : ℕ) : ℝ≥0∞ :=
  oneConst ^ 2 * (2 * surface (bivDim d) univ)

lemma twoConst_lt_top : twoConst d < ∞ :=
  ENNReal.mul_lt_top (ENNReal.pow_lt_top oneConst_lt_top)
    (ENNReal.mul_lt_top (by simp) (measure_lt_top _ _))

include hd

lemma two_modes {R₁ R₂ : ℝ} (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) (S₁ S₂ : ℝ)
    {f : Biv d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in box d R₁ S₁, ∫⁻ q in box d R₂ S₂, f (mode p + mode q) ≤
      (twoConst d * ENNReal.ofReal (R₁ * S₁) ^ 2 * ENNReal.ofReal (R₂ * S₂)) *
        ∫⁻ z, f z := by
  have hm : Measurable (fun x => ∫⁻ q in box d R₂ S₂, f (x + mode q)) :=
    Measurable.lintegral_prod_right (hf.fun_comp
      (measurable_fst.add (measurable_mode.fun_comp measurable_snd)))
  let A := ENNReal.ofReal (R₁ * S₁)
  let B := ENNReal.ofReal (R₂ * S₂)
  let U := closedBall (0 : Biv d) (R₁ * S₁)
  have hg : Measurable (fun x => ∫⁻ y, f (x + y) ∂angMeasure d) :=
    Measurable.lintegral_prod_right (hf.fun_comp (measurable_fst.add measurable_snd))
  calc
    _ ≤ (oneConst * A) * ∫⁻ x in U, ∫⁻ q in box d R₂ S₂, f (x + mode q)
        ∂volume ∂angMeasure d := one_mode hd h₁ S₁ hm
    _ ≤ (oneConst * A) * ((oneConst * B) * ∫⁻ x in U, ∫⁻ y, f (x + y)
        ∂angMeasure d ∂angMeasure d) := by
      rw [← lintegral_const_mul _ hg]
      refine mul_le_mul_right (lintegral_mono (fun x => ?_)) _
      have hx : Measurable (fun y => f (x + y)) := hf.comp (measurable_const.add measurable_id')
      exact (one_mode hd h₂ S₂ hx).trans
        (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
    _ ≤ (oneConst * A) * ((oneConst * B) *
        (2 * (A * surface (bivDim d) univ) * ∫⁻ z, f z)) :=
      mul_le_mul_right (mul_le_mul_right (angMeasure_double hd hf _) _) _
    _ = _ := by unfold A B twoConst; simp only [sq]; ac_rfl

end

section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Many modes -/

variable {κ : Type*} [Fintype κ]

section
variable {X E : Type*} [MeasurableSpace X]
  [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
  (μ : κ → Measure X) [∀ i, SigmaFinite (μ i)]
  {g : X → E} (hg : Measurable g)
  {f : E → ℝ≥0∞} (hf : Measurable f)

include hg in
private lemma sum_g_meas : Measurable (fun y : κ → X => ∑ i, g (y i)) :=
  Finset.measurable_sum _ (fun _ _ => hg.fun_comp (measurable_pi_apply _))

include hg hf

/-- Bound by integrating on a selected subproduct and multiplying by the
volume of all remaining factors. -/
lemma pi_sum_bound (p : κ → Prop) [DecidablePred p] (C : ℝ≥0∞)
    (h : ∀ z, ∫⁻ y, f ((∑ i, g (y i)) + z) ∂Measure.pi (fun i : Subtype p => μ i) ≤ C) :
    ∫⁻ y, f (∑ i, g (y i)) ∂Measure.pi μ ≤ C * ∏ i : {i // ¬p i}, μ i univ := by
  let F := fun y : (Subtype p → X) × ({i // ¬p i} → X) =>
    f ((∑ i, g (y.1 i)) + ∑ i, g (y.2 i))
  have hF : Measurable F := hf.comp (((sum_g_meas hg).fun_comp measurable_fst).add
    ((sum_g_meas hg).fun_comp measurable_snd))
  have eq := (measurePreserving_piEquivPiSubtypeProd μ p).lintegral_comp hF
  rw [lintegral_prod_symm F hF.aemeasurable] at eq
  rw [← Measure.pi_univ, ← lintegral_const]
  refine le_trans (le_of_eq (Eq.trans (lintegral_congr (fun y => ?_)) eq))
    (lintegral_mono (fun y' => h (∑ i, g (y' i))))
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  rfl

lemma pi_sum_two (e : Fin 2 ≃ κ) :
    ∫⁻ y, f (∑ i, g (y i)) ∂Measure.pi μ =
      ∫⁻ x, ∫⁻ y, f (g x + g y) ∂μ (e 1) ∂μ (e 0) := by
  have hp : MeasurePreserving (fun y => (y (e 0), y (e 1))) (Measure.pi μ)
      ((μ (e 0)).prod (μ (e 1))) :=
    (measurePreserving_piFinTwo (fun i => μ (e i))).comp
      (measurePreserving_piCongrLeft μ e).symm
  have hm : Measurable (fun z : X × X => f (g z.1 + g z.2)) :=
    hf.comp ((hg.fun_comp measurable_fst).add (hg.fun_comp measurable_snd))
  refine Eq.trans (lintegral_congr (fun y => ?_))
    ((hp.lintegral_comp hm).trans (lintegral_prod _ hm.aemeasurable))
  rw [← e.sum_comp, Fin.sum_univ_two]

lemma pi_sum_pair_bound [DecidableEq κ] {i j : κ} (hne : i ≠ j) (C : ℝ≥0∞)
    (h : ∀ z, ∫⁻ x, ∫⁻ y, f (g x + g y + z) ∂μ j ∂μ i ≤ C) :
    ∫⁻ y, f (∑ k, g (y k)) ∂Measure.pi μ ≤
      C * ∏ k ∈ Finset.univ \ {i, j}, μ k univ := by
  let p := fun k => k = i ∨ k = j
  have hm (k) : k ∈ Finset.univ \ {i, j} ↔ ¬ p k := by simp [p]
  rw [Finset.prod_subtype _ hm]
  refine pi_sum_bound μ hg hf p C (fun z => ?_)
  let u : Fin 2 → Subtype p := Fin.cases ⟨i, .inl rfl⟩ (fun _ => ⟨j, .inr rfl⟩)
  have hu : Function.Bijective u := by
    constructor
    · intro a b hab
      have eq := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hne eq).elim
      · exact (hne eq.symm).elim
      · rfl
    · rintro ⟨k, rfl | rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hz : Measurable (fun a => f (a + z)) := hf.comp (measurable_id'.add measurable_const)
  exact (pi_sum_two _ hg hz (Equiv.ofBijective u hu)).trans_le (h z)

end

@[expose] def modeSum (y : κ → V d × V d) : Biv d := ∑ k, mode (y k)

lemma measurable_modeSum : Measurable (modeSum (κ := κ) (d := d)) :=
  sum_g_meas measurable_mode

@[expose] def boxes (d : ℕ) (R S : κ → ℝ) : Set (κ → V d × V d) :=
  univ.pi (fun k => box d (R k) (S k))

lemma measurableSet_boxes (R S : κ → ℝ) : MeasurableSet (boxes d R S) :=
  .pi (countable_univ) (fun _ _ => measurableSet_box)

omit [Fintype κ] in
lemma mem_boxes {R S : κ → ℝ} {y : κ → V d × V d} :
    y ∈ boxes d R S ↔ ∀ k, ‖(y k).1‖ ≤ R k ∧ ‖(y k).2‖ ≤ S k := by
  simp only [boxes, mem_pi, mem_univ, forall_true_left, mem_box]

@[expose] def manyConst (d n : ℕ) : ℝ≥0∞ :=
  twoConst d * boxConst d ^ (n - 2)

lemma manyConst_lt_top (n : ℕ) : manyConst d n < ∞ :=
  ENNReal.mul_lt_top twoConst_lt_top (ENNReal.pow_lt_top boxConst_lt_top)

variable [DecidableEq κ] {R S : κ → ℝ} (hR : ∀ k, 0 ≤ R k) (hS : ∀ k, 0 ≤ S k)
  {i j : κ} (hne : i ≠ j)

include hd hR hS hne

/-- Paper I §2.2. Take `j` indexing the largest scale and `i` the second largest. -/
lemma many_modes {f : Biv d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in boxes d R S, f (modeSum y) ≤
      (manyConst d (Fintype.card κ) *
        ENNReal.ofReal (R i * S i) ^ 2 * ENNReal.ofReal (R j * S j) *
        ∏ k ∈ Finset.univ \ {i, j}, ENNReal.ofReal (R k * S k) ^ d) * ∫⁻ z, f z := by
  let μ := fun k => volume.restrict (box d (R k) (S k))
  let A := fun k => ENNReal.ofReal (R k * S k)
  let C := (twoConst d * A i ^ 2 * A j) * ∫⁻ z, f z
  have eq : volume.restrict (boxes d R S) = Measure.pi μ :=
    Measure.restrict_pi_pi _ _
  have h (z) : ∫⁻ x, ∫⁻ y, f (mode x + mode y + z) ∂μ j ∂μ i ≤ C := by
    have hz : Measurable (fun a => f (a + z)) := hf.comp (measurable_id'.add measurable_const)
    refine (two_modes hd (hR i) (hR j) (S i) (S j) hz).trans_eq ?_
    rw [lintegral_add_right_eq_self]
  rw [eq]
  refine (pi_sum_pair_bound μ measurable_mode hf hne C h).trans_eq ?_
  have hm (k) : μ k univ = boxConst d * ENNReal.ofReal (R k * S k) ^ d := by
    unfold μ
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      volume_box (hR k) (hS k)]
  simp only [hm, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_pair hne]
  have algebra (a i j x b p : ℝ≥0∞) :
      (a * i * j * x) * (b * p) = a * b * i * j * p * x := by ac_rfl
  unfold C A manyConst
  exact algebra ..

lemma modeSum_measure_le :
    (volume.restrict (boxes d R S)).map modeSum ≤
      (manyConst d (Fintype.card κ) *
        ENNReal.ofReal (R i * S i) ^ 2 * ENNReal.ofReal (R j * S j) *
        ∏ k ∈ Finset.univ \ {i, j}, ENNReal.ofReal (R k * S k) ^ d) • volume := by
  refine measure_le_of_integrals (fun f hf => ?_)
  rw [lintegral_map hf measurable_modeSum, lintegral_smul_measure]
  exact many_modes hd hR hS hne hf

end

/-! ## Wrapper -/

include hd

lemma multimode_bound (κ : Type*) [Fintype κ] [DecidableEq κ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R S : κ → ℝ, (∀ k, 0 < R k) → (∀ k, 0 < S k) →
      ∀ i j : κ, i ≠ j → ∀ A : Set (Biv d), MeasurableSet A →
        volume {y : κ → V d × V d | (∀ k, ‖(y k).1‖ ≤ R k ∧ ‖(y k).2‖ ≤ S k) ∧
          ∑ k, wedge (y k).1 (y k).2 ∈ A} ≤
        ENNReal.ofReal (C * (R i * S i) ^ 2 * (R j * S j) *
          ∏ k ∈ Finset.univ \ {i, j}, (R k * S k) ^ d) * volume A := by
  let c := manyConst d (Fintype.card κ)
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun R S hR hS i j hne A hA => ?_⟩
  have h := modeSum_measure_le hd (fun k => (hR k).le) (fun k => (hS k).le) hne A
  rw [Measure.map_apply measurable_modeSum hA,
    Measure.restrict_apply (hA.preimage measurable_modeSum),
    Set.inter_comm, Measure.smul_apply, smul_eq_mul] at h
  have he : boxes d R S ∩ modeSum ⁻¹' A =
      {y : κ → V d × V d | (∀ k, ‖(y k).1‖ ≤ R k ∧ ‖(y k).2‖ ≤ S k) ∧
        ∑ k, wedge (y k).1 (y k).2 ∈ A} := by
    ext y
    exact and_congr mem_boxes Iff.rfl
  have hp (k) := mul_nonneg (hR k).le (hS k).le
  have hc : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal (manyConst_lt_top _).ne
  have hci := mul_nonneg (show 0 ≤ c.toReal from ENNReal.toReal_nonneg)
    (pow_nonneg (hp i) 2)
  rw [← he, ENNReal.ofReal_mul (mul_nonneg hci (hp j)), ENNReal.ofReal_mul hci,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, hc, ENNReal.ofReal_pow (hp i),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => pow_nonneg (hp k) _)]
  simp_rw [ENNReal.ofReal_pow (hp _)]
  exact h

end OAI.MathematicalPhysics.NewtonianGravity.Angular
