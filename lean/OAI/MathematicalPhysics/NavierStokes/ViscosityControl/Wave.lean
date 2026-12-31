module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Carrier
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Flow
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
import Mathlib.Analysis.Convex.Integral
import OAI.Analysis.Volterra.Duhamel
import OAI.Analysis.ODE.CompleteFlow.Basic


open OAI.Analysis OAI.Analysis.Fourier.WeightedSobolev HeatKernel
open NormEstimates OAI.Analysis.ODE.CompleteFlow VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace ViscosityControl

open Set Filter _root_.MeasureTheory
open scoped FastNormed FastVector FastLp FastSob Topology

/-! ## A short wait from L² and L⁸ proximity -/

section

open SobolevSolution

variable {k : ℕ} (hk : 2 ≤ (Weight.polynomial k).order)
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (c : C(X, ℝ))
include hk

/-- A short additional wait. To reach a neighborhood of the target, it
suffices to get close enough to it in x8 (L² and L⁸). -/
theorem wait_of_x8 (g : C(X, Sobolev k R3)) {T : ℝ} (hT : 0 < T)
    {U} (hU : IsOpen U) (hg : g ∈ U) :
    ∃ η > 0, ∃ t < T, ∀ f : C(X, Sobolev k R3), (∀ x, maxL2L8Norm (f x - g x) ≤ η) →
      ∃ y ∈ U, (flow hk c).step t f y := by
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_maxL2L8Norm.comp g.continuous)).bddAbove
  have hg' x : maxL2L8Norm (g x) ≤ B := hB (mem_range_self x)
  have hg'' x := (hg' x).trans (le_add_of_nonneg_left zero_le_one)
  have hc x : |c x| ≤ ‖c‖ := c.norm_coe_le_norm x
  have hw : Good (.polynomial k) := good_polynomial hk
  obtain ⟨_, T', H⟩ := smooth_short zero_lt_one ‖c‖ (1 + B)
  obtain ⟨t, ht, z, hz, hs⟩ := (flow hk c).start g (lt_min hT H.pos) hU hg
  obtain ⟨ht, ht'⟩ := lt_min_iff.mp ht
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  obtain ⟨L, hL, hlip⟩ := H.lipschitz ℝ hw hw hs.1
  refine ⟨_, lt_min zero_lt_one (div_pos hε hL), t, ht, fun f hf => ?_⟩
  have hf' x : maxL2L8Norm (f x) ≤ 1 + B := calc
    _ = maxL2L8Norm (f x - g x + g x) := by rw [sub_add_cancel]
    _ ≤ _ := (maxL2L8Norm_add_le ..).trans (add_le_add (le_min_iff.mp (hf x)).1 (hg' x))
  obtain ⟨y, hs'⟩ := step_of_life hk c f hs.1 fun x =>
    lt_trans (EReal.coe_lt_coe ht') (H.lifespan_gt hw le_rfl (hc x) (hf' x))
  refine ⟨y, hball <| (ContinuousMap.dist_le hε.le).mpr fun x => ?_, hs'⟩
  have est := (hlip le_rfl (hc x) (hf' x) (hg'' x) t ⟨le_rfl, ht'.le⟩).2.trans
    ((le_div_iff₀' hL).mp (le_min_iff.mp (hf x)).2)
  rwa [dist_eq_norm, ← (hs'.2 x).2, ← (hs.2 x).2, ← solLift_self, ← solLift_self]

/-- To produce an increment it suffices to achieve weak proximity uniformly. -/
theorem kick_of_x8 (P : Set C(X, Sobolev k R3)) (g : C(X, Sobolev k R3))
    (h : ∀ (f : C(X, Sobolev k R3)), ∀ T > (0 : ℝ), ∀ ε > 0,
      ∃ p ∈ P, ∃ t ∈ Ioo 0 T, ∀ x,
        (t : EReal) < lifespan 1 (c x) (f x + p x) ∧
        maxL2L8Norm (solution 1 (c x) (f x + p x) t - (f x + g x)) ≤ ε) :
    (flow hk c).Kick P g := by
  intro f T hT U hU hf
  obtain ⟨η, hη, s, hs, hw⟩ := wait_of_x8 hk c (f + g) (half_pos hT) hU hf
  obtain ⟨p, hp, t, ⟨ht, ht'⟩, h⟩ := h f _ (half_pos hT) η hη
  obtain ⟨z, hz⟩ := step_of_life hk c (f + p) ht fun x => (h x).1
  obtain ⟨y, hy, hzy⟩ := hw z fun x => by rw [← (hz.2 x).2]; exact (h x).2
  exact ⟨p, hp, t + s, (add_lt_add ht' hs).trans_eq (add_halves _), y, hy,
    (flow hk c).trans hz hzy⟩

end

/-! ## Scalar integral estimates -/

theorem seminorm_est {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} (hp : Continuous p)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} {g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ Ioo a b, p (f x) ≤ g x) :
    p (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have h' : ∀ᵐ x ∂volume.restrict (Ioc a b), p (f x) ≤ g x := (Volterra.ae_restrict_Ioo ..).mono h
  have hi : IntegrableOn (p ∘ f) (Ioc a b) := by
    refine hg.1.mono' (hp.comp_aestronglyMeasurable hf.1.aestronglyMeasurable) ?_
    filter_upwards [h'] with x hx
    rwa [Function.comp_apply, Real.norm_of_nonneg (apply_nonneg _ _)]
  refine le_trans ?_ (integral_mono_ae hi hg.1 h')
  have j := p.convexOn.map_set_average_le hp.continuousOn isClosed_univ
    (by simpa using hab') (by simp) (Eventually.of_forall fun _ => trivial) hf.1 hi
  have pos := inv_pos.mpr (sub_pos.mpr hab')
  rw [setAverage_eq, setAverage_eq, Real.volume_real_Ioc_of_le hab, map_smul_eq_mul,
    Real.norm_of_nonneg pos.le, smul_eq_mul] at j
  exact le_of_mul_le_mul_left j pos

theorem bootstrap {t B : ℝ} {y : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 t))
    (improve : ∀ s ∈ Icc 0 t, (∀ r ∈ Ioo 0 s, y r ≤ B) → y s < B) :
    ∀ s ∈ Icc 0 t, y s < B := by
  rintro s ⟨h, h'⟩
  have ht := h.trans h'
  have h₀ := improve 0 ⟨le_rfl, ht⟩ (by simp)
  rw [← uIcc_of_le ht] at hy improve
  refine bootstrap_uIcc hy h₀.le ?_ s (Icc_subset_uIcc ⟨h, h'⟩)
  exact fun u hu hb => improve u hu fun v hv => hb v (Icc_subset_uIcc (Ioo_subset_Icc_self hv))

namespace Pulse

variable {R t : ℝ}

theorem amp_le (hR : 0 ≤ R) (ht : 0 ≤ t) : amp R t ≤ R :=
  mul_le_of_le_one_right hR (decay_le (sq_nonneg _) ht)

theorem density_nonneg {a : ℝ} (ha : 0 ≤ a) (s) : 0 ≤ density a s :=
  mul_nonneg ha (decay_nonneg ..)

theorem mass_nonneg (R s) : 0 ≤ mass R s := density_nonneg (by positivity) _

theorem density_cont (a) : Continuous (density a) := by unfold density decay; fun_prop

theorem density_integral (a t) : (∫ s in 0..t, density a s) = 1 - decay a t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -decay a s) _
    ((density_cont _).intervalIntegrable ..)]
  · simp [decay, sub_eq_add_neg, add_comm]
  · intro s _
    unfold density decay
    simpa only [Pi.neg_apply, one_mul, mul_neg, neg_neg, mul_comm a] using!
      ((hasDerivAt_id' s).mul_const a).neg.exp.neg

/-- A mean plus a decaying harmonic. Extract the mean; the harmonic
is rapidly killed from either end of the convolution. -/
theorem mean_est {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} (hp : Continuous p)
    (ht : 0 ≤ t) {f : ℝ → E} (hf : IntervalIntegrable f volume 0 t)
    {η D : ℝ} (hη : 0 ≤ η) (y : E) (hy : p y ≤ D)
    (h : ∀ s ∈ Ioo 0 t, p (f s - mass R s • y) ≤
      mass R s * (η + decay (R ^ 2) (t - s) * D)) :
    p ((∫ s in 0..t, f s) - y) ≤ 2 * η + 3 * tail R t * D := by
  have hD := (apply_nonneg _ _).trans hy
  have hs : IntervalIntegrable (fun s => mass R s • y) volume 0 t :=
    ((density_cont _).smul continuous_const).intervalIntegrable ..
  let B := 2 * (η + tail R t * D)
  have hB : 0 ≤ B := by unfold B; have := tail_nonneg R t; positivity
  have bulk : p (∫ s in 0..t, f s - mass R s • y) ≤ B := calc
    _ ≤ ∫ s in 0..t, density (R ^ 2) s * B := by
      refine seminorm_est hp ht (hf.sub hs)
        (((density_cont _).intervalIntegrable ..).mul_const _) fun s hs => (h s hs).trans ?_
      -- Spend half the decay, leaving half for integration.
      have e : decay (R ^ 2) s * decay (R ^ 2) (t - s) = decay (R ^ 2) t := by
        unfold decay; rw [← Real.exp_add]; ring_nf
      calc
        _ = density (R ^ 2) s * (2 * (decay (R ^ 2) s * η + decay (R ^ 2) t * D)) := by
          rw [← e, mass, density, density, decay_double]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_of_le_one_left hη (decay_le (sq_nonneg _) hs.1.le))
          (mul_le_mul_of_nonneg_right (decay_le_tail _ ht) hD)) (by norm_num))
          (density_nonneg (sq_nonneg _) _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const, density_integral]
      exact mul_le_of_le_one_left hB (sub_le_self _ (decay_nonneg ..))
  have rest : p (decay (2 * R ^ 2) t • y) ≤ tail R t * D := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (decay_nonneg ..)]
    exact mul_le_mul (decay_anti (by linarith only [sq_nonneg R]) ht)
      hy (apply_nonneg _ _) (tail_nonneg ..)
  rw [intervalIntegral.integral_sub hf hs, intervalIntegral.integral_smul_const, mass,
    density_integral, sub_smul, one_smul, ← sub_add] at bulk
  have e := (map_sub_le_add ..).trans (add_le_add bulk rest)
  rw [add_sub_cancel_right] at e
  exact e.trans_eq (by unfold B; ring)

/-- Time cost of the derivative in the Duhamel integral. -/
def kernel (t s : ℝ) : ℝ := (t - s) ^ (-(1 / 2 : ℝ))

theorem kernel_nonneg {s : ℝ} (h : s ≤ t) : 0 ≤ kernel t s :=
  Real.rpow_nonneg (sub_nonneg.mpr h) _

private theorem exponent : -1 < -(1 / 2 : ℝ) := by norm_num

theorem kernel_int (t) : IntervalIntegrable (kernel t) volume 0 t := by
  unfold kernel
  simpa only [one_mul] using Volterra.majorant_integrable exponent 1 0 t t

theorem kernel_integral (t) : (∫ s in 0..t, kernel t s) = 2 * √t := by
  simpa only [kernel, sub_zero, Volterra.cost_neg_half, one_mul] using
    Volterra.integral_majorant exponent 1 0 t

/-- Cost of mixed interactions. -/
def mix (R t : ℝ) := ∫ s in 0..t, kernel t s * amp R s

private theorem mix_int (R t) : IntervalIntegrable (fun s => kernel t s * amp R s) volume 0 t :=
  (kernel_int t).mul_continuousOn (amp_cont R).continuousOn

/-- Late mixed interactions are negligible. Multiply the
convolution by `t = (t-s)+s` and estimate each piece. -/
private theorem late (R : ℝ) (ht : 0 < t) : R * √t * mix R t ≤ 3 := by
  have hi := ((density_cont (R ^ 2)).intervalIntegrable (μ := volume) 0 t).const_mul √t
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr ht)
  calc
    _ = (R * t) * mix R t := by
      rw [mul_right_comm _ (mix ..), mul_assoc R, Real.mul_self_sqrt ht.le]
    _ ≤ ∫ s in 0..t, √t * density (R ^ 2) s + kernel t s := by
      rw [mix, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo ht.le
        ((mix_int R t).const_mul _) (hi.add (kernel_int t)) fun s hs => ?_
      have hp := sub_pos.mpr hs.2
      calc
        _ = ((t - s) * kernel t s) * density (R ^ 2) s + kernel t s * (s * density (R ^ 2) s) := by
          unfold amp density; ring
        _ ≤ _ := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right _ (density_nonneg (sq_nonneg _) _)
            refine le_trans ?_ (Real.sqrt_le_sqrt (sub_le_self _ hs.1.le))
            rw [kernel, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow,
              ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hp), Real.mul_self_sqrt hp.le]
          · exact mul_le_of_le_one_right (kernel_nonneg hs.2.le) (moment ..)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hi (kernel_int t), kernel_integral,
        intervalIntegral.integral_const_mul, density_integral]
      linarith [mul_nonneg (Real.sqrt_nonneg t) (decay_nonneg (R ^ 2) t)]

theorem mix_le (hR : 0 ≤ R) (ht : 0 ≤ t) : mix R t ≤ 3 := by
  rcases ht.eq_or_lt with rfl | ht'
  · norm_num [mix]
  rcases le_total (R * √t) 1 with h | h
  · refine (intervalIntegral.integral_mono_on ht (mix_int R t)
      ((kernel_int t).mul_const R) fun s hs =>
        mul_le_mul_of_nonneg_left (amp_le hR hs.1) (kernel_nonneg hs.2)).trans ?_
    rw [intervalIntegral.integral_mul_const, kernel_integral]
    linarith
  · apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h)
    exact (late R ht').trans (le_mul_of_one_le_left (by norm_num) h)

theorem mix_end (hR : 0 < R) : mix R R⁻¹ ≤ 3 * √(R⁻¹) := by
  refine le_of_mul_le_mul_left ((late R (inv_pos.mpr hR)).trans ?_) (by positivity)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity), mul_comm R,
    mul_inv_cancel_right₀ hR.ne']

theorem mixed_est {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} (hp : Continuous p)
    (ht : 0 ≤ t) {f : ℝ → E} (hf : IntervalIntegrable f volume 0 t)
    (B C : ℝ) (h : ∀ s ∈ Ioo 0 t, p (f s) ≤ kernel t s * (B + C * amp R s)) :
    p (∫ s in 0..t, f s) ≤ 2 * √t * B + mix R t * C := by
  rw [← kernel_integral, mix, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add
      ((kernel_int t).mul_const B) ((mix_int R t).mul_const C)]
  refine seminorm_est hp ht hf
    (((kernel_int t).mul_const B).add ((mix_int R t).mul_const C)) fun s hs => ?_
  exact (h s hs).trans_eq (by ring)

theorem tail_end : Tendsto (fun R => tail R R⁻¹) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  refine (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  change -(R / 8) = _
  field_simp

theorem amp_end : Tendsto (fun R => amp R R⁻¹) atTop (𝓝 0) := by
  refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [pow_one, amp, decay, sq, inv_mul_cancel_left₀ hR.ne']

end Pulse

namespace Wave

open SobolevSolution
open scoped Real

variable {k : ℕ}

/-- The low-frequency velocity left behind. -/
def response (i : Fin 3) (c : ℝ) (d : Amp k) : Vel k :=
  c • stress i (times d d)

/-! ## The quadratic term in the mild equation -/

private def integrand (c t s : ℝ) (z : Vel k) : Vel k :=
  kernel 1 t s (flux c 0 s z)

private def quad (c : ℝ) (u : ℝ → Vel k) (t : ℝ) : Vel k :=
  ∫ s in 0..t, integrand c t s (u s)

private theorem integrand_eq (c t s : ℝ) (z : Vel k) :
    integrand c t s z = c • (-HartleySpace.stokes (t - s) (HartleySpace.outer z z)) := by
  rw [integrand, kernel_flux_zero, one_mul]

variable (hk : 2 ≤ k) {c t : ℝ}
include hk

private theorem int_quad (c : ℝ) (ht : 0 ≤ t) {u : ℝ → Vel k}
    (hu : ContinuousOn u (Icc 0 t)) :
    IntervalIntegrable (fun s => integrand c t s (u s)) volume 0 t :=
  (lwp ℝ (polynomial_order hk) zero_lt_one c).integrable (.of_continuousOn hu) ⟨ht, le_rfl⟩

private theorem sol_eq (ht : 0 ≤ t) {f : Vel k} (hl : (t : EReal) < lifespan 1 c f) :
    solution 1 c f t = HartleySpace.heat t f + quad c (solution 1 c f) t := by
  have h := ((lwp ℝ (polynomial_order hk) zero_lt_one c).solves hl).eqn (right_mem_Icc.mpr ht)
  rw [Volterra.pic, free, one_mul] at h
  exact h

variable {η D L : ℝ}

omit hk in
private theorem W_recover {u v : Vel k} {A B : ℝ} (h : W (u - v) ≤ A) (h' : W v ≤ B) :
    W u ≤ A + B := by
  simpa only [sub_add_cancel] using (W_add (u - v) v).trans (add_le_add h h')

private theorem outer_change (u v : Vel k) {B : ℝ} (h : W (u - v) ≤ B) :
    W (HartleySpace.outer u u - HartleySpace.outer v v) ≤ K * (B + 2 * W v) * B := by
  have hu := W_recover h le_rfl
  have e : HartleySpace.outer u u - HartleySpace.outer v v =
      HartleySpace.outer u (u - v) + HartleySpace.outer (u - v) v := by
    rw [map_sub, map_sub, sub_apply, sub_add_sub_cancel]
  have hB := (W_nonneg _).trans h
  have hv := W_nonneg v
  have hp := K_pos
  rw [e]
  calc
    _ ≤ K * W u * W (u - v) + K * W (u - v) * W v :=
      (W_add ..).trans (add_le_add (W_outer (polynomial_order hk) ..)
        (W_outer (polynomial_order hk) ..))
    _ ≤ K * (B + W v) * B + K * B * W v := by
      have := W_nonneg (u - v)
      gcongr
    _ = _ := by ring

private theorem integrand_change {s : ℝ} (hs : s < t) (hc : 0 ≤ c)
    (u v : Vel k) {B : ℝ} (h : W (u - v) ≤ B) :
    W (integrand c t s u - integrand c t s v) ≤
      Pulse.kernel t s * ((c * K) * (B + 2 * W v) * B) := by
  have ht := sub_pos.mpr hs
  rw [integrand_eq, integrand_eq, ← smul_sub, W_smul hc, neg_sub_neg, ← neg_sub,
    map_neg_eq_map, ← map_sub, Pulse.kernel, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left
    ((W_stokes (polynomial_order hk) ht _).trans
      (mul_le_mul_of_nonneg_left (outer_change hk _ _ h) (by positivity))) hc).trans_eq (by ring)

/-! ## Bootstrap

We claim that until the end of the wave (taken at time `m.R⁻¹`), the
solution stays a bounded W-distance from the model. We use 16D for
this distance, where D bounds various ingredients independently of
frequency. Then we can close by continuity:

* The mild equation controls solution minus model minus target
  (background + response). There are four terms (`improve`):
  change in background by heat, linear wave vs model, self-stress
  of model vs response, and all remaining quadratic terms.
* Terms 1–3 are bounded, with transient parts of order D. The fourth
  term (`mixed_est`) is small on the 16D scale, the factor 16 absorbed
  by an amplitude condition on d. This closes even without waiting
  for the transients to decay.
* The bound controls speed, yielding existence for the required
  duration.

Then the same four terms prove the desired result, since at the end
they are all small (of order η) and the model itself is small.
-/

/-- End-effects small through amplitude scale D. -/
structure Late (η D R : ℝ) : Prop where
  short : 2 * √(R⁻¹) * (D * (16 * D) ^ 2) ≤ η
  mix : Pulse.mix R R⁻¹ * D ≤ η
  tail : 4 * Pulse.tail R R⁻¹ * D ≤ η
  end_amp : Pulse.amp R R⁻¹ * D ≤ η

/-- Conditions for the quantitative estimate. D is a catch-all bound
depending on the amplitude and background but independent of carrier
frequency. After the smallness condition, all remaining conditions can
be met by first taking D large, then taking the frequency large enough
depending on η and D. -/
structure Setup (m : Mode) (c : ℝ) (d : Amp k) (f : Vel k) (L η D : ℝ) : Prop where
  positive : 0 < η
  coeff : 0 ≤ c
  width : 0 < L
  band : Band L d
  small : 2 * (c * K) * W d ≤ 1 / 16

  margin : η ≤ D
  coeff_le : c * K ≤ D
  amplitude : W d ≤ D
  linear : 10 * (2 * π * L) * W d ≤ D
  fast : c * (2 * π * (L + L)) * W (times d d) ≤ D
  mean : W (response m.i c d) ≤ D
  target : W (f + response m.i c d) ≤ D

  carrier : 2 * L ≤ ‖m.a‖
  late : Late η D m.R
  background : ∀ s ∈ Icc 0 m.R⁻¹, W (HartleySpace.heat s f - f) ≤ η
  low : ∀ s ∈ Icc 0 m.R⁻¹,
    W (HartleySpace.heat s (response m.i c d) - response m.i c d) ≤ η

section Bootstrap

variable {m : Mode} {d : Amp k} {f : Vel k} (h : Setup m c d f L η D)
include h

local notation "u" => solution 1 c (f + m.seed d)
local notation "τ" => lifespan 1 c (f + m.seed d)
local notation "y" => response m.i c d

/-- The self-stress produces the low velocity with a transient error
(the fast harmonic and the rest of the low velocity still to come). -/
private theorem self_est (ht : t ∈ Icc 0 m.R⁻¹) :
    W (quad c (m.model d) t - response m.i c d) ≤ 2 * η + 3 * Pulse.tail m.R t * D := by
  refine Pulse.mean_est (continuous_W (polynomial_order hk)) ht.1
    (int_quad hk c ht.1 (m.continuous_model d).continuousOn) h.positive.le _ h.mean ?_
  have hc := h.coeff
  intro s hs
  have hs' := sub_pos.mpr hs.2
  rw [integrand_eq, m.self_stress hk d s hs', smul_comm c, ← smul_sub,
    W_smul (Pulse.mass_nonneg ..)]
  apply mul_le_mul_of_nonneg_left _ (Pulse.mass_nonneg ..)
  rw [smul_add, ← map_smul, add_sub_right_comm]
  refine (W_add ..).trans
    (add_le_add (h.low _ ⟨hs'.le, (sub_le_self _ hs.1.le).trans ht.2⟩) ?_)
  rw [W_smul hc]
  refine (mul_le_mul_of_nonneg_left (m.fast_est hk h.width h.carrier h.band hs'.le) hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.fast (Pulse.decay_nonneg ..))
  exact le_of_eq (by ring)

/-- If the solution stays within 16D of the model, bound the
quadratic error. The mixed term can cost a factor independent of
time and frequency, so we require a small amplitude. -/
private theorem mixed_est (ht : t ∈ Icc 0 m.R⁻¹) (hl : (t : EReal) < τ)
    (hb : ∀ s ∈ Ioo 0 t, W (u s - m.model d s) ≤ 16 * D) :
    W (quad c u t - quad c (m.model d) t) ≤ η + Pulse.mix m.R t * D := by
  have hc := h.coeff
  have hD := h.positive.trans_le h.margin
  have short : 2 * √t * (c * K * (16 * D) ^ 2) ≤ η := by
    refine le_trans ?_ h.late.short
    have hc := mul_nonneg h.coeff K_pos.le
    gcongr
    · exact ht.2
    · exact h.coeff_le
  have h₁ := int_quad hk c ht.1 ((lwp ℝ (polynomial_order hk) zero_lt_one c).continuous hl)
  have h₂ := int_quad hk c ht.1 (m.continuous_model d).continuousOn
  rw [quad, quad, ← intervalIntegral.integral_sub h₁ h₂]
  refine le_trans ?_ (add_le_add short le_rfl)
  apply Pulse.mixed_est (continuous_W (polynomial_order hk)) ht.1 (h₁.sub h₂)
  intro s hs
  refine (integrand_change hk hs.2 hc _ _ (hb s hs)).trans
    (mul_le_mul_of_nonneg_left ?_ (Pulse.kernel_nonneg hs.2.le))
  calc
    _ ≤ c * K * (16 * D + 2 * (Pulse.amp m.R s * W d)) * (16 * D) := by
      have := K_pos
      gcongr; exact m.model_bound hk d s
    _ = c * K * (16 * D) ^ 2 + (2 * (c * K) * W d) * (16 * D) * Pulse.amp m.R s := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h.small (by positivity)).trans_eq (by ring))
      (Pulse.amp_nonneg m.R_nonneg _))

private theorem improve (ht : t ∈ Icc 0 m.R⁻¹) (hl : (t : EReal) < τ)
    (hb : ∀ s ∈ Ioo 0 t, W (u s - m.model d s) ≤ 16 * D) :
    W (u t - m.model d t - (f + y)) ≤
      4 * η + 4 * Pulse.tail m.R t * D + Pulse.mix m.R t * D := by
  have linear := m.linear_est hk h.width h.carrier h.band ht.1
  rw [mul_right_comm] at linear
  replace linear := linear.trans (mul_le_mul_of_nonneg_right h.linear (Pulse.tail_nonneg ..))
  have e : u t - m.model d t - (f + y) =
      (HartleySpace.heat t f - f + (HartleySpace.heat t (m.seed d) - m.model d t)) +
      ((quad c (m.model d) t - y) + (quad c u t - quad c (m.model d) t)) := by
    rw [sol_eq hk ht.1 hl, map_add]
    abel
  rw [e]
  refine (W_add ..).trans ?_
  exact (add_le_add
    ((W_add ..).trans (add_le_add (h.background t ht) linear))
    ((W_add ..).trans (add_le_add (self_est hk h ht)
      (mixed_est hk h ht hl hb)))).trans_eq (by ring)

private theorem close_boot (ht : t ∈ Icc 0 m.R⁻¹) (hl : (t : EReal) < τ) :
    W (u t - m.model d t) ≤ 16 * D := by
  have hu := (lwp ℝ (polynomial_order hk) zero_lt_one c).continuous hl
  have hw : ContinuousOn (fun s => W (u s - m.model d s)) (Icc 0 t) :=
    (continuous_W (polynomial_order hk)).comp_continuousOn
      (hu.sub (m.continuous_model d).continuousOn)
  refine (bootstrap hw ?_ t ⟨ht.1, le_rfl⟩).le
  intro s hs hb
  have hD := h.positive.trans_le h.margin
  have e := improve hk h ⟨hs.1, hs.2.trans ht.2⟩
    ((EReal.coe_le_coe hs.2).trans_lt hl) hb
  calc
    _ ≤ _ := W_recover e h.target
    _ ≤ (4 * D + 4 * 1 * D + 3 * D) + D := by
      gcongr
      · exact h.margin
      · exact Pulse.tail_le _ hs.1
      · exact Pulse.mix_le m.R_nonneg hs.1
    _ < _ := by linarith only [hD]

private theorem lifespan : ((m.R⁻¹ : ℝ) : EReal) < τ := by
  apply continue_of_speed (good_polynomial hk) zero_lt_one (2 * (16 * D + m.R * W d))
  intro t ht hl x
  refine (pointwise (polynomial_order hk) _ x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact W_recover (close_boot hk h ht hl) ((m.model_bound hk d t).trans
    (mul_le_mul_of_nonneg_right (Pulse.amp_le m.R_nonneg ht.1) (W_nonneg _)))

/-- Single-wave estimate. -/
theorem wave_est :
    ((m.R⁻¹ : ℝ) : EReal) < τ ∧ W (u m.R⁻¹ - (f + y)) ≤ 7 * η := by
  have hl := lifespan hk h
  refine ⟨hl, ?_⟩
  have e := improve hk h ⟨inv_nonneg.mpr m.R_nonneg, le_rfl⟩ hl fun s hs =>
    close_boot hk h ⟨hs.1.le, hs.2.le⟩ ((EReal.coe_le_coe hs.2.le).trans_lt hl)
  have hm : W (m.model d m.R⁻¹) ≤ η :=
    (m.model_bound hk d _).trans
      ((mul_le_mul_of_nonneg_left h.amplitude
        (Pulse.amp_nonneg m.R_nonneg _)).trans h.late.end_amp)
  rw [sub_right_comm] at e
  exact (W_recover (e.trans
    (add_le_add (add_le_add le_rfl h.late.tail) h.late.mix)) hm).trans_eq (by ring)

end Bootstrap

/-! ## Uniformity and kicks -/

variable {X : Type*} [TopologicalSpace X]
    (i : Fin 3) (coeff : C(X, ℝ)) (d : C(X, Amp k))

/-- The response family. -/
def responses : C(X, Vel k) :=
  ⟨fun x => response i (coeff x) (d x), by unfold response; fun_prop⟩

/-- The seed family. -/
def seeds (n : ℕ) : C(X, Vel k) :=
  ⟨fun x => (mode i n).seed (d x), by fun_prop⟩

variable [CompactSpace X]

private theorem heat_small (f : C(X, Vel k)) (hη : 0 < η) :
    ∀ᶠ R in atTop, ∀ x, ∀ s ∈ Icc 0 (R : ℝ)⁻¹,
      W (HartleySpace.heat s (f x) - f x) ≤ η := by
  obtain ⟨C, hC, h⟩ := W_bound (E := R3) (polynomial_order hk)
  obtain ⟨T, hT, short⟩ := heat_short f (div_pos hη hC)
  filter_upwards [tendsto_inv_atTop_zero.eventually (ge_mem_nhds hT)]
    with R hR x s hs
  exact (h _).trans ((le_div_iff₀' hC).mp (short s ⟨hs.1, hs.2.trans hR⟩ x))

section

omit hk

private theorem bdd (g : X → ℝ) (hg : Continuous g) :
    ∀ᶠ D in atTop, ∀ x, g x ≤ D := by
  obtain ⟨C, hC⟩ := (isCompact_range hg).bddAbove
  filter_upwards [eventually_ge_atTop C] with D hD x using (hC (mem_range_self x)).trans hD

theorem bounded {f : X → ℝ} (hf : Continuous f) : ∃ B > 0, ∀ x, f x ≤ B :=
  ((eventually_gt_atTop (0 : ℝ)).and (bdd f hf)).exists

private theorem decays (hη : 0 < η) (hD : 0 < D) :
    ∀ᶠ R : ℝ in atTop, Late η D R := by
  have h : Tendsto (fun R : ℝ => √(R⁻¹)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.sqrt
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    ((h.const_mul 2).mul_const (D * (16 * D) ^ 2)).eventually
      (ge_mem_nhds (by simpa using hη)),
    ((h.const_mul 3).mul_const D).eventually
      (ge_mem_nhds (by simpa using hη)),
    ((Pulse.tail_end.const_mul 4).mul_const D).eventually
      (ge_mem_nhds (by simpa using hη)),
    (Pulse.amp_end.mul_const D).eventually
      (ge_mem_nhds (by simpa using hη))]
    with R hR h₁ h₂ h₃ h₄
  exact ⟨h₁, (mul_le_mul_of_nonneg_right (Pulse.mix_end hR) (by positivity)).trans h₂, h₃, h₄⟩

end

variable (hc : ∀ x, 0 ≤ coeff x)
    (small : ∀ x, 2 * (coeff x * K) * W (d x) ≤ 1 / 16)
    (band : ∀ x, Band L (d x))
include hc small band

private theorem setup (f : C(X, Vel k)) (hL : 0 < L) (hη : 0 < η) :
    ∀ᶠ D in atTop, ∀ᶠ n in atTop, ∀ x, Setup (mode i n) (coeff x) (d x) (f x) L η D := by
  let g := responses i coeff d
  have hd := (continuous_W (amp_order hk)).comp d.continuous
  filter_upwards [
    eventually_ge_atTop η,
    bdd (fun x => coeff x * K) (by fun_prop),
    bdd (fun x => W (d x)) hd,
    bdd (fun x => 10 * (2 * π * L) * W (d x)) (continuous_const.mul hd),
    bdd (fun x => coeff x * (2 * π * (L + L)) * W (times (d x) (d x)))
      ((coeff.continuous.mul continuous_const).mul
        ((continuous_W (amp_order hk)).comp (by fun_prop))),
    bdd (fun x => W (g x)) ((continuous_W (polynomial_order hk)).comp g.continuous),
    bdd (fun x => W (f x + g x))
      ((continuous_W (polynomial_order hk)).comp (f.continuous.add g.continuous))]
    with D hD hc' ha hl hf hm ht
  have h := mode_tendsto i
  filter_upwards [
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop L),
    h.eventually (decays hη (hη.trans_le hD)),
    h.eventually (heat_small hk f hη), h.eventually (heat_small hk g hη)]
    with n hn decay hfree hlow x
  refine ⟨hη, hc x, hL, band x, small x, hD, hc' x, ha x, hl x, hf x, hm x, ht x,
    ?_, decay, hfree x, hlow x⟩
  rw [mode_norm]
  exact mul_le_mul_of_nonneg_left hn (by norm_num)

/-- Single successful wave. With small band-limited amplitudes, one
can produce the quadratic response, using an initial wave with an
arbitrarily high carrier. The smallness requirement is independent of
the background and of the desired accuracy and duration. -/
theorem seed_kick (M : ℕ) :
    (flow (polynomial_order hk) coeff).Kick {p | ∃ n > M, p = seeds i d n}
      (responses i coeff d) := by
  apply kick_of_x8
  intro f T hT ε hε
  have band' x : Band (max L 1) (d x) := band_mono (band x) (le_max_left ..)
  obtain ⟨D, hD⟩ := (setup hk i coeff d hc small band' f (by positivity)
    (by positivity : 0 < ε / 14)).exists
  have h := mode_tendsto i
  obtain ⟨n, hn, hn', hp, ht⟩ := (hD.and ((eventually_gt_atTop M).and
    ((h.eventually (eventually_gt_atTop 0)).and
      ((tendsto_inv_atTop_zero.comp h).eventually (gt_mem_nhds hT))))).exists
  refine ⟨seeds i d n, ⟨n, hn', rfl⟩, _, ⟨inv_pos.mpr hp, ht⟩, fun x => ?_⟩
  obtain ⟨hl, he⟩ := wave_est hk (hn x)
  exact ⟨hl, (x8_le (polynomial_order hk) _).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq (by ring))⟩

end Wave
end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
