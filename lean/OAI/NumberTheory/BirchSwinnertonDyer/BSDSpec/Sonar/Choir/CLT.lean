module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Polarize
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Gaussian convergence by the method of moments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open ProbabilityTheory
open scoped RealInnerProductSpace

private lemma iter (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Complex.exp (z*t)) =
      fun t : ℝ => z^n * Complex.exp (z*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp).const_mul (z^n)).deriv,
      pow_succ, Complex.ofReal_one, mul_one]
    ring

private def cf (k : ℕ) : ℂ := (k.factorial:ℂ)⁻¹ * Complex.I^k

private lemma taylor (x : ℝ) (n : ℕ) :
    ‖Complex.exp (x * Complex.I) -
      ∑ k ∈ Finset.range (n+1), cf k * (x^k : ℝ)‖ ≤
      |x|^(n+1) / n.factorial := by
  let f (t : ℝ) := Complex.exp (x * Complex.I * t)
  have s (k) : ContDiff ℝ k f := by
    have : ContDiff ℝ k ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    exact (contDiff_const.mul this).cexp
  have d (k : ℕ) (t) (ht : t ∈ Icc 0 1) :
      iteratedDerivWithin k f (Icc 0 1) t = ((x:ℂ)*Complex.I)^k * f t := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (s _).contDiffAt ht]
    exact congrFun (iter _ k) t
  have e : taylorWithinEval f n (Icc 0 1) 0 1 =
      ∑ k ∈ Finset.range (n+1), cf k * (x^k : ℝ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [d k 0 (by simp)]
    simp [f, Complex.real_smul, cf]
    ring
  have b := taylor_mean_remainder_bound (n := n) (C := |x|^(n+1)) zero_le_one
    (s _).contDiffOn (right_mem_Icc.mpr zero_le_one)
    (fun t ht => by rw [d _ t ht]; simp [f, Complex.norm_exp])
  rwa [e, show f 1 = _ from congrArg Complex.exp (by simp : (x:ℂ)*Complex.I*(1:ℝ) = x*Complex.I),
    sub_zero, one_pow, mul_one] at b

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def pm (μ : Measure E) (x : E) (k : ℕ) :=
  ∫ z, ⟪x,z⟫^k ∂μ

private def approx (μ : Measure E) (x : E) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), cf k * pm μ x k

private lemma err (μ : Measure E) [IsProbabilityMeasure μ] (x : E)
    (hi : ∀ k : ℕ, Integrable (fun z => ⟪x,z⟫^k) μ)
    {n : ℕ} (hn : Even (n+1)) :
    dist (charFun μ x) (approx μ x n) ≤ pm μ x (n+1) / n.factorial := by
  have c : Integrable (fun z => Complex.exp (⟪z,x⟫*Complex.I)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall (fun z => by simp))
  have h (k) : Integrable (fun z => cf k * (⟪x,z⟫^k:ℝ)) μ :=
    (hi k).ofReal.const_mul _
  rw [dist_eq_norm, charFun_apply, approx]
  simp only [pm, ← integral_complex_ofReal, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun k _ => h k), ← integral_sub c
    (integrable_finsetSum _ (fun k _ => h k)), ← integral_div]
  refine norm_integral_le_of_norm_le ((hi _).div_const _) (.of_forall (fun z => ?_))
  rw [real_inner_comm z]
  simpa only [hn.pow_abs] using taylor ⟪z,x⟫ n

private lemma margin (n : ℕ) (x : ℝ) :
    x^(n+1) / n.factorial ≤ (Real.exp (3*x) + Real.exp (-3*x)) / 2^n := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ |x|^(n+1) / (n.factorial:ℝ) * 2^n := by gcongr ?_ / _ * _; rw [← abs_pow]; exact le_abs_self _
    _ = |x| * ((2*|x|)^n / n.factorial) := by rw [mul_pow]; ring
    _ ≤ Real.exp |x| * Real.exp (2*|x|) := mul_le_mul
      (by linarith [Real.add_one_le_exp |x|]) (Real.pow_div_factorial_le_exp _ (by positivity) _)
      (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, show |x| + 2*|x| = 3*|x| by ring]
      rcases le_or_gt 0 x with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [abs_of_neg h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (by positivity)

variable [FiniteDimensional ℝ E]

private lemma small_gaussian (μ : Measure E) [IsGaussian μ] (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, Even (n+1) ∧ pm μ x (n+1) / n.factorial < ε := by
  have i (r : ℝ) : Integrable (fun z => Real.exp (r * ⟪x,z⟫)) μ := by
    have : Integrable (fun t => Real.exp (r*t)) (μ.map (innerSL ℝ x)) := by
      rw [IsGaussian.map_eq_gaussianReal]
      exact integrable_exp_mul_gaussianReal r
    exact this.comp_measurable (innerSL ℝ x).continuous.measurable
  let g (z : E) := Real.exp (3*⟪x,z⟫) + Real.exp (-3*⟪x,z⟫)
  have h := (tendsto_const_nhds (x := ∫ z, g z ∂μ)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨2*N+1,⟨N+1, by omega⟩, lt_of_le_of_lt ?_ (hN (2*N+1) (by omega))⟩
  change _ ≤ (∫ z, g z ∂μ) / _
  rw [pm, ← integral_div, ← integral_div]
  exact integral_mono ((gaussian_power_int μ _ x).div_const _)
    (((i 3).add (i (-3))).div_const _) (fun _ => margin ..)

private lemma char_conv {μ : Measure E} [IsGaussian μ] {ν : ℕ → Measure E} (x : E)
    (hi : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) ∧
      ∀ k : ℕ, Integrable (fun z => ⟪x,z⟫^k) (ν n))
    (hp : ∀ k, Tendsto (fun n => pm (ν n) x k) atTop (𝓝 (pm μ x k))) :
    Tendsto (fun n => charFun (ν n) x) atTop (𝓝 (charFun μ x)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have e : 0 < ε/3 := by positivity
  obtain ⟨m,hm,h⟩ := small_gaussian μ x e
  have a : Tendsto (fun n => approx (ν n) x m) atTop (𝓝 (approx μ x m)) :=
    tendsto_finsetSum _ (fun k _ => ((hp k).ofReal).const_mul _)
  filter_upwards [hi, ((hp (m+1)).div_const _).eventually (gt_mem_nhds h),
    Metric.tendsto_nhds.mp a _ e] with n hn b d
  have := hn.1
  refine lt_of_le_of_lt (dist_triangle _ (approx (ν n) x m) _) ?_
  have l := (err (ν n) x hn.2 hm).trans_lt b
  have r := (err μ x (fun k => gaussian_power_int μ k x) hm).trans_lt h
  rw [dist_comm] at r
  linarith [dist_triangle (approx (ν n) x m) (approx μ x m) (charFun μ x)]

private lemma levy {μ : Measure E} [IsProbabilityMeasure μ] {ν : ℕ → Measure E}
    (hp : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hc : ∀ x, Tendsto (fun n => charFun (ν n) x) atTop (𝓝 (charFun μ x)))
    {f : E → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ z, f z ∂ν n) atTop (𝓝 (∫ z, f z ∂μ)) := by
  classical
  let P : ProbabilityMeasure E := ⟨μ,inferInstance⟩
  let Q (n) : ProbabilityMeasure E := if h : IsProbabilityMeasure (ν n) then ⟨ν n,h⟩ else P
  have e : ∀ᶠ n in atTop, (Q n : Measure E) = ν n := by
    filter_upwards [hp] with n hn
    rw [show Q n = ⟨ν n,hn⟩ from dite_eq_left hn]
    rfl
  have h : Tendsto Q atTop (𝓝 P) := ProbabilityMeasure.tendsto_of_tendsto_charFun
    (fun x => (hc x).congr' (by filter_upwards [e] with n hn; rw [hn]))
  obtain ⟨C,hC⟩ := hb
  have w : Tendsto (fun n => ∫ z, f z ∂(Q n)) atTop (𝓝 (∫ z, f z ∂μ)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (.ofNormedAddCommGroup f hf C hC)
  exact w.congr' (by filter_upwards [e] with n hn; rw [hn])

theorem moment_method (μ : Measure E) [IsGaussian μ]
    (T H : ℕ → ℝ) (Y : ℕ → ℝ → E)
    (hc : ∀ᶠ n in atTop, 0 < H n ∧ Continuous (Y n))
    (hp : ∀ x : E, ∀ k : ℕ,
      Tendsto (fun n => ∫ y, ⟪x, Y n y⟫^k ∂ordinates (T n) (H n)) atTop
        (𝓝 (∫ z, ⟪x,z⟫^k ∂μ)))
    {f : E → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ y, f (Y n y) ∂ordinates (T n) (H n)) atTop
      (𝓝 (∫ z, f z ∂μ)) := by
  let ν (n) := (ordinates (T n) (H n)).map (Y n)
  have p : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n) := by
    filter_upwards [hc] with n hn
    have := prob_ord (T n) hn.1
    exact (Measure.isProbabilityMeasure_map_iff hn.2.aemeasurable).mpr inferInstance
  refine (levy (μ := μ) p (fun x => char_conv x ?_ (fun k => ?_)) hf hb).congr' ?_
  · filter_upwards [p,hc] with n hn h
    exact ⟨hn,fun _ => (integrable_map_measure (by fun_prop) h.2.aemeasurable).mpr
      (int_ord ((continuous_const.inner h.2).pow _))⟩
  · refine (hp x k).congr' ?_
    filter_upwards [hc] with n hn
    symm
    unfold pm ν
    rw [integral_map hn.2.aemeasurable (by fun_prop)]
  · filter_upwards [hc] with n hn
    exact integral_map hn.2.aemeasurable hf.aestronglyMeasurable

/-! ## The schedule -/


private lemma set_schedule {T w : ℝ} (ht : 1 < T) (hw : w ∈ Ioc 0 1)
    (h : 60000 ≤ Real.sqrt (w * Real.log T)) :
    let q := schedule T w
    q.Valid ∧ Real.log T = q.D*q.L ∧ q.D = Real.sqrt (w * Real.log T) := by
  intro q
  have := Real.log_pos ht
  have := hw.1
  have l : q.L = Real.log T / Real.sqrt (w * Real.log T) := rfl
  have d : q.D = Real.sqrt (w * Real.log T) := by
    rw [Pitch.D, l, show q.w = w from rfl, ← mul_div_assoc, div_eq_iff (by positivity),
      Real.mul_self_sqrt (by positivity)]
  have large : 60000 ≤ q.D := h.trans d.symm.le
  have dl : q.D ≤ q.L := mul_le_of_le_one_left (by rw [l]; positivity) hw.2
  exact ⟨⟨by linarith, hw.1, hw.2, large⟩,
    by rw [d, l, mul_div_cancel₀ _ (by positivity)], d⟩

private structure Range (T H : ℕ → ℝ) (q : ℕ → Pitch) : Prop where
  large : Tendsto T atTop atTop
  depth : Tendsto (fun n => (q n).D) atTop atTop
  valid : ∀ᶠ n in atTop, (q n).Valid
  log : ∀ᶠ n in atTop, Real.log (T n) = (q n).D * (q n).L
  span : ∀ᶠ n in atTop, H n ∈ Icc (Real.log (T n)) (T n)
  high (A : ℝ) : ∀ᶠ n in atTop, Real.exp (A*(q n).L) ≤ H n

private theorem schedule_range {θ : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1)
    {T w : ℕ → ℝ} (ht : Tendsto T atTop atTop)
    (hw : ∀ᶠ n in atTop, w n ∈ Ioc 0 1)
    (hd : Tendsto (fun n => w n * Real.log (T n)) atTop atTop) :
    Range T (fun n => T n ^ θ) (fun n => schedule (T n) (w n)) := by
  let q n := schedule (T n) (w n)
  have hs := Real.tendsto_sqrt_atTop.comp hd
  have h : ∀ᶠ n in atTop, (q n).Valid ∧ Real.log (T n) = (q n).D * (q n).L ∧
      (q n).D = Real.sqrt (w n * Real.log (T n)) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 1), hw,
      hs.eventually (eventually_ge_atTop 60000)] with n a b c
    exact set_schedule a b c
  have depth : Tendsto (fun n => (q n).D) atTop atTop :=
    hs.congr' (h.mono (fun _ b => b.2.2.symm))
  refine ⟨ht,depth,h.mono (fun _ b => b.1),h.mono (fun _ b => b.2.1),
    ht.eventually (span_height hθ), fun A => ?_⟩
  filter_upwards [h, ht.eventually (eventually_gt_atTop 0),
    depth.eventually (eventually_ge_atTop (A / θ))] with n b p d
  rw [Real.rpow_def_of_pos p, Real.exp_le_exp, b.2.1, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hθ.1).mp d) b.1.L_pos.le

private theorem Range.length {T H : ℕ → ℝ} {q : ℕ → Pitch} (h : Range T H q) :
    Tendsto (fun n => (q n).L) atTop atTop :=
  tendsto_atTop_mono' _ (h.valid.mono (fun _ b => b.D_le)) h.depth

/-! ## Full readings converge in law -/

private def mid (q : Pitch) := 3 * q.L / 2

private theorem mid_mem {q : Pitch} (hq : q.Valid) : mid q ∈ q.range := by
  constructor <;> rw [mid] <;> linarith [hq.L_pos]

private def scale : ℝ := Real.sqrt (2/3)

variable {I J : Type} [Fintype I] [Fintype J]
  (P : Profile) (X : I → Voice) (a : J → I → ℂ)

private def standard (q : Pitch) (y : ℝ) :=
  scale • full P X a q (fun _ => mid q) y

private theorem standard_cont {q : Pitch} (hq : q.Valid) :
    Continuous (standard P X a q) :=
  (continuous_const (y := scale)).smul (full_continuous P X a hq (fun _ => mid_mem hq))

private lemma standard_cov {q : Pitch} (hq : q.Valid) (x : EuclideanSpace ℝ J) :
    varForm (S P X a q (fun _ => mid q)) (scale • x) = varForm (G X a) x := by
  rw [varForm_eq, varForm_eq]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have d : mid q / q.L = 3/2 := by rw [mid, div_eq_iff hq.L_pos.ne']; ring
  simp only [S, Matrix.of_apply, overlap_diag P hq, d, PiLp.smul_apply, smul_eq_mul]
  have h : scale^2 = 2/3 := Real.sq_sqrt (by norm_num)
  linear_combination x i * (G X a i j * x j) * (3/2) * h

private theorem row_cost :
    ∃ A, ∀ j i, ‖a j i‖ ≤ A := by
  obtain ⟨A,h⟩ := (finite_range (fun p : J × I => ‖a p.1 p.2‖)).bddAbove
  exact ⟨A,fun j i => h ⟨(j,i),rfl⟩⟩

private theorem standard_moment [DecidableEq J] (hg : (G X a).PosSemidef)
    (x : EuclideanSpace ℝ J) (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧
      ∀ q : Pitch, q.Valid → ∀ T H : ℝ, Real.exp (5*k*q.L) ≤ H →
        |(∫ y, ⟪x,standard P X a q y⟫^k ∂ordinates T H) -
          ∫ z, ⟪x,z⟫^k ∂multivariateGaussian 0 (G X a)| ≤ C * Real.exp (-c*q.L) := by
  obtain ⟨A,hA⟩ := row_cost a
  obtain ⟨c,C,hc,_,m⟩ :=
    scalar_moment P X k A (max 1 (∑ j, |(scale • x) j|)) (le_max_left ..)
  refine ⟨c,C,hc,fun q hq T H hH => ?_⟩
  have hu : ∀ _ : J, mid q ∈ q.range := fun _ => mid_mem hq
  have hs := S_pos P X a hq hg (u := fun _ => mid q) hu
  have h := m q hq T H hH J a hA _ hu hs k le_rfl (scale • x) (le_max_right ..)
  rw [projected_power hs, standard_cov P X a hq, ← projected_power hg] at h
  simpa only [standard, real_inner_smul_right, real_inner_smul_left] using h

private theorem standard_conv [DecidableEq J] (hg : (G X a).PosSemidef)
    {T H : ℕ → ℝ} {q : ℕ → Pitch} (h : Range T H q)
    {f : EuclideanSpace ℝ J → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ y, f (standard P X a (q n) y) ∂ordinates (T n) (H n)) atTop
      (𝓝 (∫ z, f z ∂multivariateGaussian 0 (G X a))) := by
  refine moment_method _ T H (fun n => standard P X a (q n)) ?_ ?_ hf hb
  · filter_upwards [h.high 0, h.valid] with n p v
    exact ⟨(Real.exp_pos _).trans_le p,standard_cont P X a v⟩
  intro x k
  obtain ⟨c,C,hc,m⟩ := standard_moment P X a hg x k
  have e : Tendsto (fun n => Real.exp (-c * (q n).L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (h.length.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _))
    (g := fun n => C * Real.exp (-c * (q n).L)) ?_ (by simpa using e.const_mul C)
  filter_upwards [h.high (5*k), h.valid] with n p v
  exact m _ v _ _ p

/-! ## Restriction to the box -/

private def discount (q : Pitch) :=
  q.D * Real.sqrt q.D * (Real.exp (-rate*q.D) + Real.exp (-rate*q.D))

private lemma Range.discount_zero {T H : ℕ → ℝ} {q : ℕ → Pitch} (h : Range T H q) :
    Tendsto (fun n => discount (q n)) atTop (𝓝 0) := by
  have w := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1+1/2) rate
    (by norm_num [rate])).comp h.depth
  have wa := w.add w
  rw [add_zero] at wa
  refine wa.congr' (h.valid.mono (fun n v => ?_))
  simp only [Function.comp_apply, discount, Real.rpow_add v.D_pos, Real.rpow_one,
    Real.sqrt_eq_rpow, mul_add]

private theorem big {q : Pitch} (hq : q.Valid) : 1 ≤ q.D := by linarith [hq.large]

private theorem tent_ok {q : Pitch} (hq : q.Valid) : q.Taper q.D (q.tent q.D) :=
  taper_tent hq (big hq)

private def boxed (q : Pitch) := readings P X a q (q.tent q.D)

omit [Fintype J] in
private lemma boxed_cont {q : Pitch} (hq : q.Valid) :
    Continuous (boxed P X a q) := by
  unfold boxed readings
  refine (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp (continuous_pi (fun j => ?_))
  exact continuous_const.mul (Complex.continuous_re.comp
    ((localized P X (a j)).restricted q hq _ (mid_mem hq) _ (big hq)))

theorem norm_le_mass (x : EuclideanSpace ℝ J) : ‖x‖ ≤ ∑ j, |x j| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum (fun j hj => ?_)
  rw [sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) hj) (abs_nonneg _)

private lemma reading_dist (q : Pitch) (χ : ℂ → ℝ) (y : ℝ) :
    dist (standard P X a q y) (readings P X a q χ y) ≤
      ∑ j, dist (Z P q (mix X (a j)) (mid q) y) (read P q (mix X (a j)) χ (mid q) y) := by
  rw [dist_eq_norm]
  refine (norm_le_mass _).trans (Finset.sum_le_sum (fun j _ => ?_))
  change |scale * (Z _ _ _ _ _).re - scale * (read _ _ _ _ (mid q) _).re| ≤ _
  rw [← mul_sub, ← Complex.sub_re, abs_mul, dist_eq_norm]
  have : |scale| ≤ 1 := by
    rw [scale, abs_of_nonneg (by positivity), Real.sqrt_le_iff]
    norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) this).trans (Complex.abs_re_le_norm _)

private def Major (T H C : ℝ) (q : Pitch) (A : ℝ → ℝ) : Prop :=
  Measurable A ∧ Integrable A (ordinates T H) ∧
    (∫ y, A y ∂ordinates T H) ≤ C * discount q ∧
    ∀ y ∈ Icc T (T+H), ∀ χ, q.Taper q.D χ →
      dist (standard P X a q y) (readings P X a q χ y) ≤ A y

variable {T H : ℕ → ℝ} {q : ℕ → Pitch}

private theorem major (h : Range T H q) :
    ∃ C, ∀ᶠ n in atTop, ∃ A, Major P X a (T n) (H n) C (q n) A := by
  choose C hc using fun j => (localized P X (a j)).estimate
  refine ⟨∑ j, C j, ?_⟩
  filter_upwards [h.large.eventually (eventually_all.mpr hc), h.valid, h.log, h.span] with n w v l s
  choose A m i b d using fun j => w j _ s _ v _ (big v)
  refine ⟨fun y => ∑ j, A j y, Finset.measurable_sum _ (fun j _ => m j),
    integrable_finsetSum _ (fun j _ => i j), ?_, fun y hy χ ht => ?_⟩
  · rw [integral_finsetSum _ (fun j _ => i j), Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => (b j).trans ?_)
    rw [l, mul_div_cancel_right₀ _ v.L_pos.ne', discount]
    simp only [mul_assoc, le_refl]
  · refine (reading_dist ..).trans (Finset.sum_le_sum (fun j _ => ?_))
    exact dist_Z_read _ _ _ _ v (mid_mem v) ht
      (fun S => (d j y hy).2 χ ht S _ (fun _ => mid_mem v))

private theorem boxed_conv [DecidableEq J] (hg : (G X a).PosSemidef)
    (h : Range T H q)
    {f : EuclideanSpace ℝ J → ℝ} (hf : ∃ B, LipschitzWith B f) (hb : ∃ C, ∀ z, |f z| ≤ C) :
    Tendsto (fun n => ∫ y, f (boxed P X a (q n) y) ∂ordinates (T n) (H n)) atTop
      (𝓝 (∫ z, f z ∂multivariateGaussian 0 (G X a))) := by
  obtain ⟨B,b⟩ := hf
  obtain ⟨C,hC⟩ := major P X a h
  apply (standard_conv P X a hg h b.continuous hb).congr_dist
  have z : Tendsto (fun n => (B:ℝ)*(C * discount (q n))) atTop (𝓝 0) := by
    simpa using (h.discount_zero.const_mul C).const_mul (B:ℝ)
  refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ z
  filter_upwards [h.valid, hC] with n v m
  obtain ⟨A,_,i,w,d⟩ := m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w B.coe_nonneg)
  rw [dist_eq_norm, ← integral_sub, ← integral_const_mul]
  · refine norm_integral_le_of_norm_le (i.const_mul _) ?_
    filter_upwards [ae_ord] with y hy
    rw [← dist_eq_norm]
    exact (b.dist_le_mul ..).trans
      (mul_le_mul_of_nonneg_left (d y hy _ (tent_ok v)) B.coe_nonneg)
  · exact int_ord (b.continuous.comp (standard_cont P X a v))
  · exact int_ord (b.continuous.comp (boxed_cont P X a v))

theorem law_of_positive [DecidableEq J] (hg : (G X a).PosSemidef) : Law P X a := by
  intro θ hθ T' w ht hw hd
  have h := schedule_range hθ ht hw hd
  refine ⟨h.valid, fun _ hf hb => boxed_conv P X a hg h hf hb, fun ε he => ?_⟩
  obtain ⟨C,hC⟩ := major P X a h
  have z := h.discount_zero.const_mul C
  rw [mul_zero] at z
  filter_upwards [h.valid,hC,z.eventually (gt_mem_nhds (half_pos he))] with n v m b
  obtain ⟨A,g,i,r,d⟩ := m
  refine ⟨fun y => A y + A y, g.add g, i.add i, ?_, fun y hy χ hχ => ?_⟩
  · rw [integral_add i i]
    exact (add_lt_add (r.trans_lt b) (r.trans_lt b)).trans_le (add_halves ε).le
  · have l := d y hy χ hχ
    rw [dist_comm] at l
    exact (dist_triangle ..).trans (add_le_add l (d y hy _ (tent_ok v)))

theorem realization_of_positive
    (pos : ∀ (J : Type) [Fintype J] (a : J → I → ℂ), (G X a).PosSemidef) :
    Realization P X where
  localized := localized P X
  positive := pos
  law _ _ _ a := law_of_positive P X a (pos _ _)
  positive_shift _ _ a _ hq _ hu := S_pos P X a hq (pos _ _) hu
  mixed := mixed_of_positive P X pos

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
