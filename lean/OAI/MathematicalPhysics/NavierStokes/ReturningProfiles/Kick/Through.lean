module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Evolution
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Absorb
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Lift
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Gauge

/-!
# Through the kick window

Combine the critical heat estimate, the H³ continuation argument and the
absorption lemma. See `Plan.passage`.
-/

open OAI.Analysis.VectorCalculus (R3)
open OAI.Analysis
open Fourier.WeightedSobolev OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation
open OAI.MathematicalPhysics.NavierStokes.BoundedMild
open scoped NormEstimates VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open _root_.MeasureTheory Set
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

local notation "α" => (1 / 8 : ℝ)

section
/-!
## Critical heat estimate

For a heat flow with data in L³, bound the time integral of
(L⁴ norm to the eighth power). We give a direct Gaussian proof
(splitting the estimates at amplitude inverse square-root of time).
-/

open Filter Analysis.HeatKernel.KernelOperators
open scoped ENNReal

section

variable {t T : ℝ}

lemma norm_power (p : ℕ) (hp : p ≠ 0) (f : HeatKernel.Leb p R3) : ‖f‖ ^ p = ∫ x, ‖f x‖ ^ p :=
  eLpNorm_toReal_pow p hp (Lp.memLp f)

-- Truncate the fourth power for amplitudes above T = (√t)⁻¹.
def cut (T x : ℝ) := min (x ^ 4) (T ^ 2 * x ^ 2)

lemma cut_nonneg (T x) : 0 ≤ cut T x := by unfold cut; positivity

lemma cut_le {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) : cut T x ≤ T * x ^ 3 := by
  rcases le_total x T with h | h
  · refine min_le_of_left_le ?_
    rw [pow_succ']
    gcongr
  · refine min_le_of_right_le ?_
    rw [pow_succ' x 2, ← mul_assoc, sq T]
    gcongr

lemma amgm {x y T : ℝ} (hy : 0 ≤ y) (h : y ≤ 2 * T) :
    x * y ^ 3 ≤ (3 / 4) * y ^ 4 + 2 * cut T x := by
  rw [cut, mul_min_of_nonneg _ _ (by norm_num), add_min]
  have hs := sq_nonneg (y ^ 2 - x * y)
  apply le_min
  · linarith only [hs, sq_nonneg (y ^ 2 - x ^ 2), sq_nonneg (x ^ 2)]
  · linarith only [hs, sq_nonneg (y ^ 2),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy h 2) (sq_nonneg x)]

lemma sup_bound {k x T : ℝ} (hk : 0 ≤ k) (h : k ≤ T ^ 3)
    (hx : 0 ≤ x) (hT : 0 ≤ T) : k * x ≤ T * (k + x ^ 3) := by
  rw [mul_add]
  rcases le_total x T with hx | hx
  · rw [mul_comm k]
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right h (hT.trans hx)).trans ?_)
    rw [pow_succ' T, mul_assoc, pow_succ x]
    gcongr

-- Output is O(T). Can pay for its fourth power with the *truncated*
-- fourth power of input.
lemma jensen (hT : 0 ≤ T)
    {f : R3 → R3} (hf : Paid volume (fun x => ‖f x‖ ^ 3) 1)
    {k : R3 → ℝ} (hk : Paid volume k 1) (hk0 : ∀ x, 0 ≤ k x) (hkT : ∀ x, k x ≤ T ^ 3)
    {b} (hp : Paid volume (fun x => cut T ‖f x‖ * k x) b) :
    ‖∫ x, k x • f x‖ ^ 4 ≤ 8 * b := by
  set y := ‖∫ x, k x • f x‖
  have hy : 0 ≤ y := norm_nonneg _
  have h : y ≤ 2 * T := by
    rw [mul_comm, show (2 : ℝ) = 1 + 1 by norm_num, ← mul_one y]
    refine Paid.norm_integral zero_le_one (((hk.add hf).mul hT).mono (.of_forall fun x => ?_))
    dsimp only
    rw [mul_one, norm_smul, Real.norm_of_nonneg (hk0 _)]
    exact sup_bound (hk0 x) (hkT x) (norm_nonneg _) hT
  have hm : y * y ^ 3 ≤ ((3 / 4) * y ^ 4) * 1 + 2 * b := by
    refine Paid.norm_integral (by positivity)
      (((hk.mul (by positivity)).add (hp.mul (by positivity))).mono (.of_forall fun x => ?_))
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (hk0 _), mul_assoc, mul_comm (k x),
      ← mul_assoc 2, ← add_mul]
    exact mul_le_mul_of_nonneg_right (amgm hy h) (hk0 x)
  linarith only [hm]

local notation "q" => (1 / 2 : ℝ)

lemma gauss_le (ht : 0 < t) (x : R3) : HeatKernel.gaussianKernel t x ≤ (t ^ (-q)) ^ 3 := by
  rw [gaussianKernel_real, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))).trans ?_
  gcongr
  exact le_mul_of_one_le_left ht.le (by linarith [Real.two_le_pi])

variable {f : HeatKernel.Leb 3 R3} (hf : Paid volume (fun x => ‖f x‖ ^ 3) 1)
include hf

lemma fourth (ht : 0 < t) {b} (hp : Paid volume (fun x => cut (t ^ (-q)) ‖f x‖) b) :
    ‖HeatKernel.heatLp 3 4 t f‖ ^ 4 ≤ 8 * b := by
  have hg : Paid volume (HeatKernel.gaussianKernel (d := 3) t) 1 :=
    .of_integral (integrable_gaussianKernel ht) (gaussianKernel_nonneg _) (integral_gaussianKernel ht).le
  have hm : Measurable (fun x => ‖f x‖) := (Lp.stronglyMeasurable f).measurable.norm
  obtain ⟨g, hpaid, hcol⟩ := hp.swap
    (fun x y => cut (t ^ (-q)) ‖f x‖ * HeatKernel.gaussianKernel t (y - x))
    (fun _ _ => mul_nonneg (cut_nonneg ..) (gaussianKernel_nonneg ..))
    (Measurable.aemeasurable (.mul (Measurable.comp
        (show Measurable (cut (t ^ (-q))) by unfold cut; fun_prop)
        (hm.comp measurable_fst))
      ((contDiff_gaussianKernel t).continuous.measurable.comp (measurable_snd.sub measurable_fst))))
    (.of_forall fun x =>
      ((hg.comp (measurePreserving_sub_right volume x)).mul (cut_nonneg ..)).trans (mul_one _).le)
  refine (norm_power 4 (by decide) _).trans_le
    (((hpaid.mul (by norm_num : (0 : ℝ) ≤ 8)).mono ?_).integral)
  have ha : (HeatKernel.heatLp 3 4 t f : R3 → R3) =ᵐ[volume] HeatKernel.heat t f := HeatKernel.heatLp_ae (by norm_num) ht f
  filter_upwards [ha, hcol] with y hy hc
  rw [hy, HeatKernel.heat, ite_eq_right ht.ne', ← convolution_flip, convolution_def]
  exact jensen (by positivity) hf (hg.comp (Measure.measurePreserving_sub_left volume y))
    (fun _ => gaussianKernel_nonneg ..) (fun _ => gauss_le ht _) hc

-- The truncation lets us use `bill`, hence integrate in time.
lemma eighth (ht : 0 < t) {b} (hp : Paid volume (fun x => bill q 2 ‖f x‖ t) b) :
    ‖HeatKernel.heatLp 3 4 t f‖ ^ 8 ≤ 64 * b := by
  let T := t ^ (-q)
  have hT : 0 < T := by unfold T; positivity
  have hl := fourth hf ht ((hf.mul hT.le).mono
    (.of_forall fun _ => cut_le (norm_nonneg _) hT.le))
  simp only [bill, ht, ↓reduceIte, show q - 1 = -q by norm_num] at hp
  have hr := fourth hf ht ((hp.mul (inv_nonneg.mpr hT.le)).mono
    (.of_forall fun _ => (inv_mul_cancel_left₀ hT.ne' _).ge))
  rw [show 8 = 4 + 4 from rfl, pow_add]
  refine (mul_le_mul hl hr (by positivity) (by positivity)).trans_eq ?_
  field_simp; ring

def size (f : HeatKernel.Leb 3 R3) (t : ℝ) := if 0 < t then ‖HeatKernel.heatLp 3 4 t f‖ else 0

omit hf

/-- L⁸ in time with unit input budget. -/
lemma heat_eight (h : ‖f‖ ≤ 1) : Paid volume (fun t => size f t ^ 8) 256 := by
  have hf : Paid volume (fun x => ‖f x‖ ^ 3) 1 :=
    .of_integral ((Lp.memLp f).integrable_norm_pow (by decide)) (fun _ => by positivity)
      ((norm_power 3 (by decide) f).symm.trans_le (pow_le_one₀ (norm_nonneg f) h))
  obtain ⟨g, hg, hcol⟩ := (hf.mul (by norm_num : 0 ≤ 2 / q)).swap
    (fun x => bill q 2 ‖f x‖) (fun _ _ => bill_nonneg (norm_nonneg _) _)
    ((measurable_bill q 2).comp
      ((((Lp.stronglyMeasurable f).measurable.comp measurable_fst).norm).prodMk
        measurable_snd)).aemeasurable
    (.of_forall fun _ => bill_paid (by norm_num) 2 (norm_nonneg _))
  rw [show 256 = 64 * ((2 / q) * 1) by norm_num]
  refine (hg.mul (by norm_num)).mono ?_
  filter_upwards [hcol] with t ht
  rw [size]
  split_ifs with ht'
  · exact eighth hf ht' ht
  · rw [zero_pow (by decide)]
    exact mul_nonneg (by norm_num) ht.nonneg

lemma pay_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ^ 7 ≤ x ^ 8 + y ^ 8 := by
  rcases le_total x y with h | h
  · exact le_add_of_nonneg_of_le (by positivity) (by rw [pow_succ' y 7]; gcongr)
  · exact le_add_of_le_of_nonneg (by rw [pow_succ' x 7]; gcongr) (by positivity)

lemma pay_test {x y f : ℝ → ℝ} (hx : Test T x) (hy : ∀ t, 0 ≤ y t)
    (hp : Paid (during T) (fun t => y t ^ 8) 256) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ t, f t = c * y t) :
    Paid (during T) (fun t => f t * x t ^ 7) (257 * c) := by
  rw [mul_comm, show (257 : ℝ) = 256 + 1 by norm_num]
  refine ((hp.add hx.paid).mul hc).mono (.of_forall fun t => ?_)
  dsimp only
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pay_product (hy t) (hx.nonneg t)) hc

/-- Test against a seventh power after translating. -/
lemma heat_paid {x : ℝ → ℝ} (hx : Test T x) (e : ℝ) (f : HeatKernel.Leb 3 R3) :
    Paid (during T) (fun t => size f (t - e) * x t ^ 7) (257 * ‖f‖) := by
  obtain ⟨g, hg, he⟩ : ∃ g : HeatKernel.Leb 3 R3, ‖g‖ ≤ 1 ∧ ‖f‖ • g = f := by
    by_cases h : f = 0
    · exact ⟨0, by simp, by simp [h]⟩
    · exact ⟨_, (norm_smul_inv_norm (𝕜 := ℝ) h).le, smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _⟩
  refine pay_test hx (y := fun t => size g (t - e))
    (fun _ => by unfold size; split_ifs <;> positivity)
    (((heat_eight hg).comp (measurePreserving_sub_right volume e)).restrict (during_le T))
    (norm_nonneg _) fun t => ?_
  nth_rw 1 [← he]
  unfold size
  split_ifs
  · rw [map_smul, norm_smul, norm_norm]
  · rw [mul_zero]

end

/-! ## Heat evolution of one impulse -/

variable {d T : ℝ} {v : X} {x : ℝ → ℝ}

lemma leray_four : ∃ C > (0 : ℝ), ∀ v : X,
    ‖(HartleySpace.leray v).toLp 4‖ ≤ C * ‖v.toLp 4‖ := by
  obtain ⟨C, hc, h⟩ := HeatKernel.leray_lp ℝ hp4 (by norm_num)
  refine ⟨C, hc, fun v => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hc.le,
    ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae (HartleySpace.toLp_ae order_ok hp4 _),
    eLpNorm_congr_ae (HartleySpace.toLp_ae order_ok hp4 v)]
  exact h v

lemma h34 : (3 : ℝ≥0∞) ≤ 4 := by norm_num

lemma split_heat {f g} (hs : Split v f g) {t : ℝ} (ht : 0 < t) :
    (HartleySpace.heat t v).toLp 4 = HeatKernel.heatLp 3 4 t f + HeatKernel.heatLp 4 4 t g := by
  have tz : 0 < RCLike.re t := ht
  have hsub : (⇑(v.toLp 4 - g)) =ᵐ[volume] f := by
    filter_upwards [Lp.coeFn_sub (v.toLp 4) g, HartleySpace.toLp_ae order_ok hp4 v, hs]
    intro x hx hv he
    rw [hx, Pi.sub_apply, hv, he, add_sub_cancel_right]
  have he : HeatKernel.heatLp 4 4 t (v.toLp 4 - g) = HeatKernel.heatLp 3 4 t f := by
    refine Lp.ext ((HeatKernel.heatLp_ae le_rfl tz _).trans ?_)
    rw [HeatKernel.heat_congr tz hsub]
    exact (HeatKernel.heatLp_ae h34 tz f).symm
  rw [← he, map_sub, sub_add_cancel]
  exact SobolevSolution.Smoothing.heat_diag order_ok hp4 ht.le _

def echo (s : ℝ) (v : X) (t : ℝ) : ℝ :=
  if s ≤ t then ‖HartleySpace.toLp 4 (HartleySpace.heat (max (t - s) 0) (HartleySpace.leray v))‖ else 0

lemma echo_nonneg (s v t) : 0 ≤ echo s v t := by
  unfold echo; split_ifs <;> positivity

lemma measurable_echo {f : ℝ → X} (hf : Continuous f) :
    Measurable (Function.uncurry (fun s => echo s (f s))) := by
  unfold Function.uncurry echo
  exact .ite (measurableSet_le measurable_fst measurable_snd)
    (((HartleySpace.toLp 4).continuous.comp ((Plan.flow_cont hf).comp continuous_swap)).norm.measurable)
    measurable_const

lemma Test.const (hx : Test T x) (hd : 0 < d) (hT : T ∈ Icc 0 d)
    {B : ℝ} (hB : 0 ≤ B) :
    Paid (during T) (fun t => B * x t ^ 7) (257 * (d ^ α * B)) := by
  let a := (d ^ α)⁻¹
  have he : a ^ 8 = d⁻¹ := by
    unfold a; rw [inv_pow, ← Real.rpow_mul_natCast hd.le]
    norm_num
  have ha : 0 ≤ a := by unfold a; positivity
  refine pay_test hx (fun _ => ha) ?_ (by positivity) (fun _ => by unfold a; field_simp)
  refine .of_integral (integrable_const _) (fun _ => by positivity) ?_
  simpa [integral_during hT.1, he] using
    ((mul_inv_le_iff₀ hd).mpr (by simpa using hT.2) : T * d⁻¹ ≤ 1).trans
      (by norm_num : (1 : ℝ) ≤ 256)

-- One impulse v at s: use Leray *after* evolution, split the heat
-- contribution, take infimum. Exact-time response can be ignored.
lemma impulse :
    ∃ C : ℝ, 0 < C ∧ ∀ {d T x}, 0 < d → T ∈ Icc 0 d → Test T x → ∀ s v,
      Paid (during T) (fun t => echo s v t * x t ^ 7) (C * price d v) := by
  obtain ⟨C, hC, h⟩ := leray_four
  have hc : 0 < C * 257 := by positivity
  refine ⟨_, hc, fun {d T x} hd hT hx s v => ?_⟩
  let j := fun t => echo s v t * x t ^ 7
  have split (f g) (hs : Split v f g) :
      Paid (during T) j ((C * 257) * (‖f‖ + d ^ α * ‖g‖)) := by
    rw [mul_assoc, mul_add]
    refine (((heat_paid hx s f).add (hx.const hd hT (norm_nonneg _))).mul hC.le).mono ?_
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s := by simp [ae_iff]
    filter_upwards [hne.filter_mono (ae_mono (during_le T))] with t ht
    dsimp only [j]
    rw [← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (hx.nonneg _) _)
    rw [echo]
    split_ifs with he
    · have hr := sub_pos.mpr (lt_of_le_of_ne he (Ne.symm ht))
      rw [max_eq_left hr.le, HartleySpace.heat,
        ← HartleySpace.leray_heatTo hr.le (fun _ => le_rfl), size, ite_eq_left hr]
      refine (h (HartleySpace.heat _ v)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [split_heat hs hr]
      exact (norm_add_le ..).trans (add_le_add le_rfl (Shift.linear_le hr.le _))
    · unfold size; split_ifs <;> positivity
  have hm : Measurable (echo s v) :=
    (measurable_echo continuous_const).comp (measurable_const.prodMk measurable_id)
  have h0 t : 0 ≤ j t := mul_nonneg (echo_nonneg ..) (pow_nonneg (hx.nonneg t) _)
  refine Paid.of_integral ((split _ _ (split_left v)).integrable
    (hm.aemeasurable.mul (hx.meas.pow_const _)) h0) h0 ?_
  exact (div_le_iff₀' hc).mp
    (le_price fun f g hs => (div_le_iff₀' hc).mpr (split f g hs).integral)

namespace Plan

/-- Superpose: the L⁸ bound in dual form. -/
lemma injection_paid :
    ∃ C : ℝ, 0 < C ∧ ∀ {d} (P : Plan d) {T x}, 0 < d → T ∈ Icc 0 d → Test T x →
      Paid (during T) (fun t => ‖HartleySpace.toLp 4 (P.injection t)‖ * x t ^ 7) (C * P.cost) := by
  obtain ⟨C, hC, h⟩ := impulse
  refine ⟨C, hC, ?_⟩
  intro d P T x hd hT hx
  have hw : (0 : ℝ) ≤ d / 2 := by positivity
  have hp : Paid (during (d / 2)) (fun s => price d (P.force s))
      (∫ s in (0 : ℝ)..d / 2, price d (P.force s)) :=
    .of_integral (((price_continuous hd).comp P.continuous).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (fun _ => price_nonneg hd _) (integral_during hw _).le
  have h0 t := pow_nonneg (hx.nonneg t) 7
  obtain ⟨g, hg, hcol⟩ := (hp.mul hC.le).swap
    (fun s t => echo s (P.force s) t * x t ^ 7)
    (fun _ _ => mul_nonneg (echo_nonneg ..) (h0 _))
    (((measurable_echo P.continuous).aemeasurable).mul (hx.meas.comp_snd.pow_const 7))
    (.of_forall fun _ => h hd hT hx _ _)
  rw [cost, charge, mul_add, Finset.mul_sum]
  have hj := Paid.sum Finset.univ (fun i => h hd hT hx (P.event i).val (P.jump i))
  refine (hj.add hg).mono ?_
  filter_upwards [during_ae T, hcol] with t ht hc
  rw [injection, map_add, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) (h0 t)).trans ?_
  rw [add_mul, ← Finset.sum_mul]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_right ((norm_sum_le ..).trans (Finset.sum_le_sum ?_)) (h0 t)
    intro i _
    rw [echo]
    split_ifs with he
    · rw [P.leray_jump, max_eq_left (sub_nonneg.mpr he)]
    · rw [map_zero, norm_zero]
  · rw [← (HartleySpace.toLp 4).intervalIntegral_comp_comm (P.flow_integrable ..),
      ← integral_during (le_min ht.1.le hw)]
    refine Paid.norm_integral (h0 t)
      ((hc.restrict (during_mono (min_le_right ..))).mono ?_)
    filter_upwards [during_ae (min t (d / 2))] with s hs
    rw [echo, ite_eq_left (lt_min_iff.mp hs.2).1.le]

end Plan

end

local notation "pair" => outerLp 4 4 2 ℝ
local notation "β" => (-7 / 8 : ℝ)

lemma pair_bounded : ∃ D > 0, ‖pair‖ ≤ D := ⟨_, lt_max_of_lt_right zero_lt_one, le_max_left ..⟩

section
/-!
## H³ continuation through kicks, from L⁴ control

An alternative to spatial interpolation in differential energy estimates.
In Hartley L¹ (Wiener), given L⁴ control, the kernel obeys a linear
growth inequality by interpolation of two estimates. Thus by Gronwall,
uniform Wiener bound, hence likewise uniform H³ bound.
-/

abbrev M := VectorCalculus.Mat 3 3 ℝ

/-! ## The two continuation estimates -/

section Wiener

open Analysis.Fourier.WeightedSobolev.HartleySpace
open Real (sqrt)

variable {t : ℝ}

lemma probe : ∃ L : X →L[ℝ] HeatKernel.Leb 1 R3, ∀ x, ‖L x‖ = x.hartL1 := by
  let L : X →ₗ[ℝ] HeatKernel.Leb 1 R3 :=
    { toFun x := (integrable_hartleyTransform order_ok x).toL1 _
      map_add' x y := by
        rw [← Integrable.toL1_add, Integrable.toL1_eq_toL1_iff, map_add]
        exact Lp.coeFn_add ..
      map_smul' a x := by
        rw [RingHom.id_apply, ← Integrable.toL1_smul, Integrable.toL1_eq_toL1_iff, map_smul]
        exact Lp.coeFn_smul .. }
  have eq (x : X) : ‖L x‖ = x.hartL1 := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((integrable_hartleyTransform order_ok x).coeFn_toL1.mono fun _ => congrArg _)
  exact ⟨L.mkContinuous _ (fun x => (eq x).trans_le (hartL1_control order_ok x).2), eq⟩

lemma mass (ht : 0 < t) :
    MemLp (heatSymbol (t / 2)) 2 volume ∧
      sqrt (∫ ξ, (heatSymbol (t / 2) ξ) ^ 2) ≤ t ^ (-3 / 4 : ℝ) := by
  have eq : (∫ ξ, (heatSymbol (t / 2) ξ) ^ 2) =
      (Real.pi / (t * (2 * Real.pi) ^ 2)) ^ (3 / 2 : ℝ) := by
    have aux ξ : (heatSymbol (t / 2) ξ) ^ 2 =
        Real.exp (-(t * (2 * Real.pi) ^ 2) * ‖ξ‖ ^ 2) := by
      rw [heatSymbol, sq, ← Real.exp_add]
      ring_nf
    simp_rw [aux]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_R3]
    norm_num
  constructor
  · rw [memLp_two_iff_integrable_sq (Diffusion.meas _)]
    exact of_not_not fun h => (ne_of_gt (eq.symm ▸ (by positivity))) (integral_undef h)
  · rw [eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (-3 / 4 : ℝ) = -(3 / 2 * (1 / 2)) by norm_num, Real.rpow_neg_eq_inv_rpow]
    gcongr
    field_simp
    linarith [Real.two_le_pi]

/-- Charge for A(K(t)σ) against either A or L² of σ. -/
lemma split (ht : 0 < t) (z : Sobolev 3 M) :
    (HartleySpace.stokes t z).hartL1 ≤ (sqrt (t / 2))⁻¹ *
      min z.hartL1 (t ^ (-3 / 4 : ℝ) * ‖z.hartleyTransform‖) := by
  obtain ⟨h, fee⟩ := mass ht
  have hz := (Lp.memLp z.hartleyTransform).norm
  have hi := h.integrable_mul hz
  have hp : 0 < t / 2 := by positivity
  rw [← Product.L1_reflect, hartL1]
  refine (integral_mono_ae (integrable_hartleyTransform order_ok _).norm
    (hi.const_mul (sqrt (t / 2))⁻¹) ?_).trans ?_
  · filter_upwards [(z.hasHart.stokes ht).reflect.ae] with ξ eq
    have e := Stokes.add (t / 2) (t / 2) (-ξ) (z.hartleyTransform ξ)
    rw [add_halves, Diffusion.neg] at e
    rw [eq, neg_neg, e, norm_smul, Real.norm_of_nonneg (Diffusion.nonneg ..),
      Pi.mul_apply, mul_left_comm _ (heatSymbol ..)]
    exact mul_le_mul_of_nonneg_left (Stokes.bound hp ..) (Diffusion.nonneg ..)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · exact integral_mono hi (integrable_hartleyTransform order_ok z).norm fun ξ =>
      mul_le_of_le_one_left (norm_nonneg _) (Diffusion.contract hp.le _)
  · refine (integral_mul_le_sqrt_mul_sqrt h hz).trans ?_
    rw [← norm_L2_sq, Real.sqrt_sq (norm_nonneg _)]
    gcongr

/-- Linear rate in the Wiener norm given L⁴ control. -/
lemma low {B : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ x : X, ‖x.toLp 4‖ ≤ B →
      (response t x).hartL1 ≤ C * t ^ β * x.hartL1 := by
  obtain ⟨A, hA, h⟩ := pair_bounded
  let D := ‖hartley (E := M)‖ * (A * B ^ 2)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨sqrt (4 * D), by positivity, fun {t} ht x hx => ?_⟩
  let z := HartleySpace.outer x x
  have hx0 := Product.L1_nn x
  have hz : z.hartL1 ≤ 2 * x.hartL1 * x.hartL1 := by
    rw [show z = _ from congrArg (fun L => L x x) (outer_eq ..)]
    refine (hartL1_bilinear order_ok ..).trans ?_
    rw [ContinuousLinearMap.norm_bilinearRestrictScalars]
    gcongr
    exact mul_le_of_le_one_right (by positivity) VectorCalculus.norm_outerCLM_le
  have hz' : ‖z.hartleyTransform‖ ≤ D := by
    rw [← hartley_toL2 z]
    refine hartley.le_of_opNorm_le_of_le le_rfl ?_
    rw [SobolevSolution.outer_four order_ok, sq, ← mul_assoc]
    exact (pair).le_of_opNorm₂_le_of_le h hx hx
  refine le_of_sq_le_sq ?_ (by positivity)
  have h₁ := (split ht z).trans
    (mul_le_mul_of_nonneg_left ((min_le_left ..).trans hz) (by positivity))
  have h₂ := (split ht z).trans
    (mul_le_mul_of_nonneg_left ((min_le_right ..).trans
      (mul_le_mul_of_nonneg_left hz' (by positivity))) (by positivity))
  rw [sq (HartleySpace.hartL1 _)]
  refine (mul_le_mul h₁ h₂ (Product.L1_nn _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity), inv_div,
    mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (t ^ β), ← Real.rpow_add ht,
    show β + β = -1 + (-3 / 4) by norm_num,
    Real.rpow_add ht, Real.rpow_neg_one]
  ring

lemma high {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → ∀ x : X, x.hartL1 ≤ B →
      ‖response t x‖ ≤ C * t ^ (-1 / 2 : ℝ) * ‖x‖ := by
  refine ⟨2 ^ (3 + 2) * B, by positivity, fun {t} ht x hx => ?_⟩
  rw [neg_div, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  refine ((norm_stokes_le ht _).trans (mul_le_mul_of_nonneg_left
    ((ViscosityControl.Pulse.H_outer (m := 3) order_ok _).trans
      (mul_le_mul_of_nonneg_left hx (by positivity))) (by positivity))).trans_eq ?_
  ring

end Wiener

/-! ## Continuation -/

open Analysis.Volterra

namespace Plan

variable {d : ℝ}

def seen (P : Plan d) (g : X) (T : ℝ) : Set X :=
  {x | ∃ t ∈ Icc 0 T, ∃ u, P.Solves g t u ∧ u t = x}

variable {P : Plan d} {g : X} {T : ℝ}

-- To gain control on solutions up to any prefix, map Duhamel through
-- a linear probe and check a linear inequality under existing control.
lemma bootstrap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : X →L[ℝ] E) {k A : ℝ} (hk : -1 < k) (hA : 0 ≤ A)
    (hL : ∀ {t : ℝ}, 0 < t → ∀ x ∈ P.seen g T,
      ‖L (response t x)‖ ≤ A * t ^ k * ‖L x‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ P.seen g T, ‖L x‖ ≤ B := by
  obtain ⟨C, hC⟩ := P.feed_bound g T
  refine ⟨max 0 (gain A k (T - 0) * (1 + ‖L‖ * C)), le_max_left .., ?_⟩
  rintro _ ⟨z, hz, u, hu, rfl⟩
  obtain ⟨_, hb⟩ := hu.bound
  refine le_max_of_le_right (gronwall_growth
    (J := fun t s => -L (response (t - s) (u s))) hA
    hk ⟨_, hb.map L⟩ ((hC.mono le_rfl hz.2).map L) ?_ ?_ hz)
  · intro t ht
    rw [hu.formula ht, map_sub, intervalIntegral.integral_neg,
      L.intervalIntegral_comp_comm (hu.integrable ht), sub_eq_add_neg]
  · intro t ht s hs
    have hsz := hs.2.le.trans ht.2
    have hx : u s ∈ P.seen g T := ⟨s, ⟨hs.1.le, hsz.trans hz.2⟩, u, hu.mono hsz, rfl⟩
    rw [norm_neg]
    exact (hL (sub_pos.mpr hs.2) _ hx).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (by have := sub_pos.mpr hs.2; positivity))

lemma exists_of_four (B : ℝ)
    (h : ∀ t ∈ Icc 0 T, ∀ u, P.Solves g t u → ‖(u t).toLp 4‖ ≤ B) :
    ∃ u, P.Solves g T u := by
  obtain ⟨L, hL⟩ := probe
  obtain ⟨A, hA, ha⟩ := low (B := B)
  obtain ⟨C, hC, hc⟩ := bootstrap (P := P) (g := g) (T := T)
    L (show -1 < β by norm_num) hA (by
      rintro _ ht _ ⟨_, hs, _, hu, rfl⟩
      rw [hL, hL]
      exact ha ht _ (h _ hs _ hu))
  obtain ⟨D, hD, hd⟩ := high hC
  obtain ⟨H, -, hh⟩ := bootstrap (ContinuousLinearMap.id ℝ X)
    (show -1 < (-1 / 2 : ℝ) by norm_num) hD
    (fun ht x hx => hd ht x ((hL x).symm.trans_le (hc x hx)))
  exact exists_of_bound ⟨H, fun t ht u hu => hh _ ⟨t, ht, u, hu, rfl⟩⟩

end Plan

end

/-! ## Passage through the kicks -/

namespace Plan
open _root_.MeasureTheory

lemma rate (M : ℝ) :
    ∃ A > 0, ∃ Q > 0, ∀ {d t : ℝ}, 0 < d → 0 < t → ∀ x y : X, ‖HartleySpace.toLp 4 y‖ ≤ M / d ^ α →
      let w := ‖HartleySpace.toLp 4 (x - y)‖
      ‖HartleySpace.toLp 4 (response t x - response t y)‖ ≤ t ^ β * (A / d ^ α * w + Q * w ^ 2) := by
  obtain ⟨C, hC, h⟩ := HeatKernel.norm_stokesLp_le hp4 (𝕜 := ℝ) 1
  obtain ⟨D, hD, hpair⟩ := pair_bounded
  refine ⟨2 * (C * D) * max M 1, by positivity, C * D, by positivity, ?_⟩
  intro d t hd ht x y hy
  simp only [map_sub]
  have he : (4 : ENNReal)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv, ← div_eq_mul_inv, ENNReal.add_halves] <;> simp
  have hh : ‖HeatKernel.stokesLp 2 4 t‖ ≤ C * t ^ β := by
    rw [show β = HeatKernel.heatGain 3 2 4 - 1 / 2 by norm_num [HeatKernel.heatGain]]
    exact h ht (HeatKernel.KernelOperators.sector_ofReal ht.le)
  simp_rw [response, SobolevSolution.Smoothing.stokes order_ok hp4 hp4 he hp4 ht]
  rw [← map_sub]
  have hy := hy.trans (div_le_div_of_nonneg_right (le_max_left M 1) (by positivity))
  set u := x.toLp 4
  set v := y.toLp 4
  set L := max M 1 / d ^ α
  have hx := (norm_le_norm_sub_add u v).trans (add_le_add le_rfl hy)
  have hp : ‖pair u u - pair v v‖ ≤ D * (‖u - v‖ + L) * ‖u - v‖ + D * ‖u - v‖ * L := by
    refine (Volterra.bilinear_sub_le ..).trans ?_
    gcongr
  exact ((HeatKernel.stokesLp 2 4 t).le_of_opNorm_le_of_le hh hp).trans_eq (by unfold L; ring)

-- Apply to disturbed solution vs reference.
lemma comparison (M : ℝ) :
    ∃ A > 0, ∃ Q > 0, ∃ C > 0, ∀ {d T g u v} {P : Plan d}, 0 < d → T ∈ Icc (0 : ℝ) d →
      P.Solves g T u → (quiet d).Solves g T v → (∀ t ∈ Icc 0 T, ‖HartleySpace.toLp 4 (v t)‖ ≤ M / d ^ α) →
        Subsolution (A / d ^ α) Q (C * P.cost) T (fun t => ‖HartleySpace.toLp 4 (P.injection t)‖)
          (fun t => ‖HartleySpace.toLp 4 (u t - v t)‖) := by
  obtain ⟨A, hA, Q, hQ, hr⟩ := rate M
  obtain ⟨C, hC, hi⟩ := injection_paid
  refine ⟨A, hA, Q, hQ, C, hC, ?_⟩
  intro d T g u v P hd hT hu hv hm
  refine ⟨hT.1, fun _ => norm_nonneg _, ?_, ?_, fun _ => norm_nonneg _,
    fun ht _ hx => hi P hd ⟨ht.1, ht.2.trans hT.2⟩ hx, ?_⟩
  · exact ((HartleySpace.toLp 4).continuous.comp_aestronglyMeasurable
      (hu.meas.sub hv.meas)).norm.aemeasurable
  · obtain ⟨_, hU⟩ := hu.bound
    obtain ⟨_, hV⟩ := hv.bound
    exact ⟨_, fun _ ht => (hU.sub hV).map (HartleySpace.toLp 4) ht⟩
  · intro t ht c b hc hb
    let J := fun s => response (t - s) (u s) - response (t - s) (v s)
    have hi := hu.integrable ht
    have hj := hv.integrable ht
    have hi' : IntervalIntegrable J volume 0 t := hi.sub hj
    have he : u t - v t = P.injection t - ∫ s in (0 : ℝ)..t, J s := by
      rw [hu.formula ht, hv.formula ht, feed, feed, injection_quiet,
        intervalIntegral.integral_sub hi hj]
      abel
    rw [he, map_sub, ← (HartleySpace.toLp 4).intervalIntegral_comp_comm hi']
    refine (mul_le_mul_of_nonneg_right (norm_sub_le ..) hc).trans ?_
    rw [add_mul, ← integral_during ht.1]
    refine add_le_add le_rfl (Paid.norm_integral hc (hb.mono ?_))
    filter_upwards [during_ae t] with s hs
    exact mul_le_mul_of_nonneg_right
      (hr hd (sub_pos.mpr hs.2) _ _ (hm s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) hc

/-- With the reference bounded in rescaled L⁴ we can pass through [0,3*d/4]
and make an accurate visit after the disturbances. -/
public theorem passage (M : ℝ) :
    ∃ ε > 0, ∃ C > 0, ∀ {d g v} (P : Plan d),
      0 < d → (quiet d).Solves g (3 * d / 4) v →
      (∀ t ∈ Icc (0 : ℝ) (3 * d / 4), ‖HartleySpace.toLp 4 (v t)‖ ≤ M / d ^ α) → P.cost ∈ Ico 0 ε →
      ∃ u, P.Solves g (3 * d / 4) u ∧
        ∃ t ∈ Ioo (d / 2 : ℝ) (3 * d / 4), d ^ α * ‖HartleySpace.toLp 4 (u t - v t)‖ ≤ C * P.cost := by
  obtain ⟨A, hA, Q, hQ, C, hC, hcomp⟩ := comparison M
  obtain ⟨ε, hε, D, hD, h⟩ := absorption hA hQ
  refine ⟨ε / C, by positivity, 2 * (D * C), by positivity, ?_⟩
  intro d g v P hd hv hm hc
  have hi : C * P.cost ∈ Ico 0 ε :=
    ⟨mul_nonneg hC.le hc.1, (lt_div_iff₀' hC).mp hc.2⟩
  have htime : 3 * d / 4 ≤ d := by linarith only [hd]
  -- Sup estimate on prefixes for continuation.
  have hex : ∃ u, P.Solves g (3 * d / 4) u := by
    obtain ⟨B, hB⟩ := P.injection_bounded (3 * d / 4)
    refine exists_of_four
      (D * (‖(HartleySpace.toLp 4 : X →L[ℝ] _)‖ * B) + M / d ^ α) fun t ht u hu => ?_
    have hs := hcomp hd ⟨ht.1, ht.2.trans htime⟩ hu (hv.mono ht.2)
      (fun s hs => hm s ⟨hs.1, hs.2.trans ht.2⟩)
    refine (norm_le_norm_sub_add ..).trans (add_le_add ?_ (hm t ht))
    rw [← map_sub]
    exact (h hd (ht.2.trans htime) hi hs).2
      (fun _ hr => hB.map (HartleySpace.toLp 4) ⟨hr.1, hr.2.trans ht.2⟩) t ⟨ht.1, le_rfl⟩
  -- Spacetime estimate for a visit.
  obtain ⟨u, hu⟩ := hex
  have hs := hcomp hd ⟨by positivity, htime⟩ hu hv hm
  rw [mul_assoc, mul_assoc D]
  exact ⟨u, hu, hs.visit hd (mul_nonneg hD.le hi.1) (h hd htime hi hs).1⟩

end Plan

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick
