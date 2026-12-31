module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ParamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Supported parametrix, one patch (Zd1.3)

The result is `kernel`, below. We give an explicit version of the transposed segment
parametrix in Zd1.3, on unit-periodic functions in Cartesian coordinates. Take velocity
rather than endpoint independent of start (and segments of short time δ rather than time 1).
This lets us prove the gain of derivatives just with translation-invariant operators.
We verify directly the transposed formulas; no formal adjoint or dual Sobolev space is needed.

* The kernel `a` is smooth with unit integral, supported in a compact velocity patch.
  Write `τ(t,v)f(x) = f(x - t v)` and `av(a,t) = ∫ a(v) τ(t,v) dv`.
* `seg(a,δ) = ∫₀^δ t av(a,t) dt`.
  For scalar source `f`, use `H i j f = seg(a(v) vᵢ vⱼ,δ) f`.
  The segment formula gives `∂i ∂j (H i j f) = f` (summed) up to an endpoint
  smoothing error `av(endpoint(a),δ) f`. The endpoint kernel contains the
  would-be derivative-of-source terms too: integrate by parts in velocity.
* On Fourier modes, `av` is a multiplier with rapid decay in `t * frequency`,
  again by integration by parts in velocity. So `seg` gains two derivatives
  (or one derivative and a factor δ, useful for one-sided corrections).
* For vector source `F`, use
  `K i k F = ∑ j, ∂j (H i j Fₖ + H k j Fᵢ - H i k Fⱼ)`.
  It is symmetric, and `∑ k, ∂k (K i k F)` reduces to scalar recovery for `Fᵢ`:
  terms one and three cancel. We implement this with `∂j` commuted inside H.
-/

/-! ## The segment formula -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Segments

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open MeasureTheory _root_.Set _root_.Filter
open scoped _root_.ContDiff

local notation "Idx" => Fin 3
local notation "V₃" => V 3

/-- Smooth kernel supported in the patch K. -/
@[ext]
structure Kernel (K : Set V₃) where
  fn : V₃ → ℝ
  smooth : ContDiff ℝ ∞ fn
  outside (v : V₃) : v ∉ K → fn v = 0
  compact : IsCompact K

variable {K : Set V₃} (a : Kernel K)

/-- Average translates of f against a rescaled kernel. -/
def av (t : ℝ) (f : V₃ → ℝ) (x : V₃) : ℝ :=
  ∫ v in K, a.fn v * f (x - t • v)

/-- The segment operator; order -2. -/
def seg (δ : ℝ) (f : V₃ → ℝ) (x : V₃) : ℝ :=
  ∫ t in Icc 0 δ, t * av a t f x

lemma Kernel.cont : Continuous a.fn := a.smooth.continuous

variable {t δ : ℝ} {f g : V₃ → ℝ}

lemma av_integrable (hf : Continuous f) (x : V₃) :
    IntegrableOn (fun v => a.fn v * f (x - t • v)) K :=
  (a.cont.mul (by fun_prop)).continuousOn.integrableOn_compact a.compact

lemma av_cont {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [FirstCountableTopology X] (hf : Continuous f)
    {s : X → ℝ} {y : X → V₃} (hs : Continuous s) (hy : Continuous y) :
    Continuous fun z => av a (s z) f (y z) :=
  continuous_parametric_integral_of_continuous
    ((a.cont.comp continuous_snd).mul (by fun_prop)) a.compact

lemma seg_integrable (hf : Continuous f) (x : V₃) :
    IntegrableOn (fun t => t * av a t f x) (Icc 0 δ) :=
  (continuous_id.mul (av_cont a hf continuous_id continuous_const)).continuousOn
    |>.integrableOn_compact isCompact_Icc

lemma seg_cont (hf : Continuous f) : Continuous (seg a δ f) :=
  continuous_parametric_integral_of_continuous
    (continuous_snd.mul (av_cont a hf continuous_snd continuous_fst)) isCompact_Icc

lemma av_sub (hf : Continuous f) (hg : Continuous g) :
    av a t (f - g) = av a t f - av a t g := by
  funext x
  simp only [av, Pi.sub_apply, mul_sub]
  exact integral_sub (av_integrable a hf x) (av_integrable a hg x)

lemma seg_sub (hf : Continuous f) (hg : Continuous g) :
    seg a δ (f - g) = seg a δ f - seg a δ g := by
  funext x
  simp only [seg, Pi.sub_apply, av_sub a hf hg, mul_sub]
  exact integral_sub (seg_integrable a hf x) (seg_integrable a hg x)

lemma av_zero {x : V₃} (hf : ∀ v ∈ K, f (x - t • v) = 0) :
    av a t f x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun v hv => by rw [hf v hv, mul_zero]

lemma seg_zero {x : V₃} (hf : ∀ t ∈ Icc 0 δ, ∀ v ∈ K, f (x - t • v) = 0) :
    seg a δ f x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [av_zero a (hf t ht), mul_zero]

namespace Kernel

def moment (i : Idx) : Kernel K where
  fn v := a.fn v * v i
  smooth := a.smooth.mul (by fun_prop)
  outside v hv := by rw [a.outside v hv, zero_mul]
  compact := a.compact

def second (i j : Idx) := (a.moment j).moment i

lemma second_symm (i j : Idx) : a.second i j = a.second j i := by
  ext v
  exact mul_right_comm ..

def deriv (i : Idx) : Kernel K where
  fn := pd i a.fn
  smooth := (a.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  outside v hv := by
    have : a.fn =ᶠ[nhds v] 0 :=
      (a.compact.isClosed.isOpen_compl.eventually_mem hv).mono a.outside
    simp [pd, this.fderiv_eq]
  compact := a.compact

/-- Endpoint kernel: contains the value and first derivative terms. -/
def endpoint : Kernel K where
  fn v := a.fn v + ∑ i, ((a.moment i).deriv i).fn v
  smooth := a.smooth.add (ContDiff.sum fun i _ => Kernel.smooth _)
  outside v hv := by simp [outside _ v hv]
  compact := a.compact

lemma integrable_mul (hf : Continuous f) : Integrable (fun v => a.fn v * f v) := by
  refine (a.cont.mul hf).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact a.compact fun v hv => ?_)
  by_contra h
  exact hv (by rw [Pi.mul_apply, a.outside v h, zero_mul])

end Kernel

lemma pd_cont (hf : ContDiff ℝ 1 f) (i : Idx) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma av_eq_integral (x : V₃) :
    av a t f x = ∫ v, a.fn v * f (x - t • v) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by rw [a.outside v hv, zero_mul]

/-- Integration by parts in the velocity variable. -/
lemma av_deriv (hf : ContDiff ℝ 1 f) (i : Idx) :
    av (a.deriv i) t f = t • av a t (pd i f) := by
  funext x
  let g v := f (x - t • v)
  have hg : ContDiff ℝ 1 g := hf.comp (by fun_prop)
  have hpd (v) : pd i g v = -(t * pd i f (x - t • v)) := by
    have h := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp v
      (((hasFDerivAt_id v).const_smul t).const_sub x)).fderiv
    change fderiv ℝ g v = _ at h
    simp [pd, h]
  have h : (∫ v, a.fn v * pd i g v) = -(∫ v, pd i a.fn v * g v) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((a.deriv i).integrable_mul hg.continuous) (a.integrable_mul (pd_cont hg i))
      (a.integrable_mul hg.continuous) (fun v _ => a.smooth.differentiable (by simp) v)
      (fun v _ => hg.differentiable one_ne_zero v)
  rw [Pi.smul_apply, smul_eq_mul, av_eq_integral, av_eq_integral, ← integral_const_mul]
  change (∫ v, pd i a.fn v * g v) = _
  rw [← neg_inj, ← h, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with v
  rw [hpd, mul_neg, mul_left_comm]

lemma av_diff (hf : ContDiff ℝ 1 f) (x : V₃) (t : ℝ) :
    HasDerivAt (fun t => av a t f x)
      (-(∑ i, av (a.moment i) t (pd i f) x)) t := by
  let F' (t : ℝ) v := -(∑ i, (a.moment i).fn v * pd i f (x - t • v))
  have hc : Continuous (Function.uncurry F') :=
    (continuous_finsetSum _ fun i _ => ((a.moment i).cont.comp continuous_snd).mul
      ((pd_cont hf i).comp (by fun_prop))).neg
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod a.compact).exists_bound_of_continuousOn
    hc.continuousOn
  unfold av
  rw [← integral_finsetSum _ (fun i _ => av_integrable _ (pd_cont hf i) x), ← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t one_pos)
    (.of_forall fun s => (av_integrable a hf.continuous x).aestronglyMeasurable)
    (av_integrable a hf.continuous x)
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    (continuousOn_const.integrableOn_compact a.compact)
    (.of_forall fun v s _ => ?_)).2
  · filter_upwards [ae_restrict_mem a.compact.measurableSet] with v hv s hs
    exact hC (s, v) ⟨hs, hv⟩
  · convert! ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const v).const_sub x)).const_mul (a.fn v) using 1
    simp only [F', Kernel.moment, mul_assoc, pd, ← Finset.mul_sum, one_smul, map_neg, mul_neg]
    congr 2
    simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, ← Pi.single_smul]
    simp only [smul_eq_mul, mul_one, Finset.univ_sum_single]

lemma endpoint_eq (hf : ContDiff ℝ 1 f) (x : V₃) (t : ℝ) :
    av a.endpoint t f x =
      av a t f x + t * ∑ j, av (a.moment j) t (pd j f) x := by
  have h : av a.endpoint t f x =
      av a t f x + ∑ j, av ((a.moment j).deriv j) t f x := by
    simp only [av, Kernel.endpoint, add_mul, Finset.sum_mul]
    rw [← integral_finsetSum _ (fun j _ => av_integrable _ hf.continuous x)]
    exact integral_add (av_integrable a hf.continuous x)
      (integrable_finsetSum _ (fun j _ => av_integrable _ hf.continuous x))
  simp_rw [h, av_deriv _ hf, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Scalar recovery by segment integration (Zd1.3). -/
theorem recover
    (ha : ∫ v in K, a.fn v = 1) (hδ : 0 ≤ δ)
    (hf : ContDiff ℝ 1 f) (hp : ∀ j, ContDiff ℝ 1 (pd j f)) (x : V₃) :
    ∑ i, ∑ j, seg (a.second i j) δ (pd i (pd j f)) x =
      f x - av a.endpoint δ f x := by
  -- Follow the endpoint operator along the segment.
  let g i j t := t * av (a.second i j) t (pd i (pd j f)) x
  have hc (i j) : Continuous (g i j) :=
    continuous_id.mul (av_cont _ (pd_cont (hp j) i) continuous_id continuous_const)
  have hd (t) : HasDerivAt (fun s => -av a.endpoint s f x) (∑ j, ∑ i, g i j t) t := by
    simp_rw [endpoint_eq a hf]
    convert! ((av_diff a hf x t).add ((hasDerivAt_id' t).mul
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        av_diff (a.moment j) (hp j) x t))).neg using 1
    simp [g, Kernel.second, ← Finset.mul_sum]
  have hc' (j) : Continuous fun t => ∑ i, g i j t :=
    continuous_finsetSum _ fun i _ => hc i j
  have start : av a.endpoint 0 f x = f x := by
    rw [endpoint_eq a hf]
    simp [av, integral_mul_const, ha]
  rw [Finset.sum_comm]
  calc
    _ = ∫ t in Icc 0 δ, ∑ j, ∑ i, g i j t := by
      rw [integral_finsetSum _ fun j _ => (hc' j).integrableOn_Icc]
      exact Finset.sum_congr rfl fun j _ =>
        (integral_finsetSum _ (fun i _ => (hc i j).integrableOn_Icc)).symm
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((continuous_finsetSum _ fun j _ => hc' j).intervalIntegrable ..), start]
      abel

lemma exists_kernel {U : Set V₃} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ K ⊆ U, ∃ a : Kernel K, ∫ v in K, a.fn v = 1 := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hv)
  let b : ContDiffBump v := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hs : Function.support (b.normed volume) ⊆ Metric.closedBall v r := by
    rw [b.support_normed_eq]
    exact Metric.ball_subset_closedBall
  let a : Kernel (Metric.closedBall v r) := {
    fn := b.normed volume
    smooth := b.contDiff_normed
    outside := fun _ h => of_not_not (fun hn => h (hs hn))
    compact := isCompact_closedBall ..
  }
  exact ⟨_, hK, a, (setIntegral_eq_integral_of_forall_compl_eq_zero a.outside).trans
    b.integral_normed⟩

/-! ## Fourier estimates -/

open PDE

lemma coeff_smul (c : ℝ) (f : V₃ → ℝ) (n : Freq) :
    coeff (c • f) n = c • coeff f n :=
  coeff_mul c f n

lemma coeff_pd (hc : ContDiff ℝ 1 f) (hp : IsPeriodic f) (i : Idx) (n : Freq) :
    coeff (pd i f) n = (Complex.I * freqVal n i) * coeff f n :=
  coeff_clm_pd hp hc i (ContinuousLinearMap.id ℝ ℝ) n

lemma av_periodic (hp : IsPeriodic f) : IsPeriodic (av a t f) := by
  intro x n
  unfold av
  congr 1
  funext v
  rw [add_sub_right_comm, hp]

lemma seg_periodic (hp : IsPeriodic f) : IsPeriodic (seg a δ f) := by
  intro x n
  unfold seg
  simp_rw [av_periodic a hp x n]

lemma coeff_integral
    {X : Type} [MeasureSpace X] [MetricSpace X] [ProperSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)]
    {S : Set X} (hS : IsCompact S)
    {F : V₃ → X → ℝ} (hc : Continuous (Function.uncurry F)) (n : Freq) :
    coeff (fun x => ∫ v in S, F x v) n = ∫ v in S, coeff (fun x => F x v) n := by
  unfold coeff vol
  simp_rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (((continuous_mode _).comp continuous_fst).mul (Complex.continuous_ofReal.comp hc))
    |>.continuousOn |>.integrableOn_compact (isCompact_cube.prod hS)

lemma coeff_av (hc : Continuous f) (hp : IsPeriodic f) (n : Freq) :
    coeff (av a t f) n = ∫ v in K, a.fn v • (mode n (-(t • v)) * coeff f n) := by
  unfold av
  rw [coeff_integral a.compact ((a.cont.comp continuous_snd).mul (by fun_prop))]
  congr 1
  funext v
  rw [← coeff_translate hp, ← coeff_smul]
  rfl

lemma coeff_seg (hc : Continuous f) (n : Freq) :
    coeff (seg a δ f) n = ∫ t in Icc 0 δ, t • coeff (av a t f) n := by
  unfold seg
  rw [coeff_integral isCompact_Icc
    (continuous_snd.mul (av_cont a hc continuous_snd continuous_fst))]
  simp_rw [← coeff_smul]
  rfl

lemma coeff_av_pd (hc : ContDiff ℝ 1 f) (hp : IsPeriodic f) (i : Idx) (n : Freq) :
    coeff (av a t (pd i f)) n = (Complex.I * freqVal n i) * coeff (av a t f) n := by
  rw [coeff_av a (pd_cont hc i) (hp.pd i), coeff_av a hc.continuous hp,
    coeff_pd hc hp, ← integral_const_mul]
  simp_rw [mul_smul_comm, mul_left_comm (mode n _)]

/-- Differentiation commutes with segment integration. -/
lemma pd_seg (hc : ContDiff ℝ 1 f) (hp : IsPeriodic f)
    (hs : ContDiff ℝ 1 (seg a δ f)) (i : Idx) :
    pd i (seg a δ f) = seg a δ (pd i f) := by
  refine eq_of_coeff_eq ((seg_periodic a hp).pd i) (pd_cont hs i)
    (seg_periodic a (hp.pd i)) (seg_cont a (pd_cont hc i)) fun n => ?_
  rw [coeff_pd hs (seg_periodic a hp), coeff_seg a hc.continuous, coeff_seg a (pd_cont hc i),
    ← integral_const_mul]
  simp_rw [coeff_av_pd a hc hp, mul_smul_comm]

/-- Each frequency factor (scaled by t) can be paid for by a kernel derivative,
by integration by parts in velocity. This gives rapid decay by induction. -/
lemma decay_step (hc : ContDiff ℝ 1 f) (hp : IsPeriodic f)
    (ht : t ∈ Icc (0 : ℝ) 1) (n : Freq) :
    (1 + t * √(weight n)) * ‖coeff (av a t f) n‖ ≤
      2 * ‖coeff (av a t f) n‖ + ∑ i, ‖coeff (av (a.deriv i) t f) n‖ := by
  have hw : √(weight n) ≤ 1 + ∑ i, |freqVal n i| := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    rw [weight, add_sq, one_pow]
    refine add_le_add (le_add_of_nonneg_right (by positivity)) ?_
    simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (fun i _ => abs_nonneg (freqVal n i))
  have hc' (i) : ‖coeff (av (a.deriv i) t f) n‖ =
      t * |freqVal n i| * ‖coeff (av a t f) n‖ := by
    rw [av_deriv a hc, coeff_smul, coeff_av_pd a hc hp, norm_smul_of_nonneg ht.1]
    simp [mul_assoc]
  simp_rw [hc', ← Finset.sum_mul, ← add_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw ht.1)).trans
  rw [mul_add, mul_one, ← add_assoc, ← one_add_one_eq_two]
  exact add_le_add (add_le_add le_rfl ht.2) le_rfl

lemma decay (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t}, t ∈ Icc (0 : ℝ) 1 → ∀ {f : V₃ → ℝ},
      ContDiff ℝ 1 f → IsPeriodic f → ∀ n,
      (1 + t * √(weight n)) ^ m * ‖coeff (av a t f) n‖ ≤ C * ‖coeff f n‖ := by
  induction m generalizing a with
  | zero =>
    let C := ∫ v in K, ‖a.fn v‖
    have hC : 0 ≤ C := integral_nonneg fun v => norm_nonneg _
    refine ⟨C + 1, by positivity, fun {t} ht {f} hc hp n => ?_⟩
    rw [pow_zero, one_mul, coeff_av a hc.continuous hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show C ≤ C + 1 by simp) (norm_nonneg _))
    unfold C
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le
      ((a.cont.norm.mul continuous_const).continuousOn.integrableOn_compact a.compact)
    exact .of_forall fun v => by rw [Pi.mul_apply, norm_smul, norm_mul, norm_mode, one_mul]
  | succ m ih =>
    choose C hC bound using ih
    refine ⟨2 * C a + ∑ i, C (a.deriv i),
      add_pos_of_pos_of_nonneg (mul_pos two_pos (hC _))
        (Finset.sum_nonneg fun _ _ => (hC _).le), fun {t} ht {f} hc hp n => ?_⟩
    rw [pow_succ, mul_assoc]
    have ht0 := ht.1
    apply (mul_le_mul_of_nonneg_left (decay_step a hc hp ht n)
      (show 0 ≤ (1 + t * √(weight n)) ^ m by positivity)).trans
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_left_comm, mul_assoc (2 : ℝ) (C a)]
    exact add_le_add (mul_le_mul_of_nonneg_left (bound _ ht hc hp n) zero_le_two)
      (Finset.sum_le_sum fun _ _ => bound _ ht hc hp n)

lemma gain {C b : ℝ} (hC : 0 ≤ C) {m k : ℕ} (hf : HBall m f b)
    (hp : IsPeriodic g) (hc : Continuous g)
    (h : ∀ n, √(weight n) ^ k * ‖coeff g n‖ ≤ C * ‖coeff f n‖) :
    HBall (m + k) g (C * b) := by
  refine HBall.of_scalar hp hc (mul_nonneg hC hf.nonneg) fun S => ?_
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf.scalar S) (sq_nonneg C))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hw := (weight_pos n).le
  calc
    _ = weight n ^ m * (√(weight n) ^ k * ‖coeff g n‖) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hw, pow_add, mul_assoc]
    _ ≤ weight n ^ m * (C * ‖coeff f n‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h n) _) (pow_nonneg hw _)
    _ = _ := by rw [mul_pow, mul_left_comm]

lemma av_bound (ht : t ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V₃ → ℝ} {b : ℝ}, HBall 0 f b → ContDiff ℝ 1 f →
      HBall m (av a t f) (C * b) := by
  obtain ⟨C, hC, h⟩ := decay a m
  have ht0 := ht.1
  have hD : 0 < C / t ^ m := by positivity
  refine ⟨_, hD, fun {f b} hf hc => ?_⟩
  nth_rw 1 [← Nat.zero_add m]
  apply gain hD.le hf (av_periodic a hf.periodic)
    (av_cont a hf.continuous continuous_const continuous_id)
  intro n
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos ht0 m)]
  rw [← mul_assoc, ← mul_pow]
  apply le_trans _ (h ⟨ht0.le, ht.2⟩ hc hf.periodic n)
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)

/-- The time integration gains powers of frequency W:
`∫₀^δ t / (1 + t W)³ dt ≤ min (δ / W) (1 / W²)` for W > 0. -/
lemma integrate_gain {δ W B : ℝ} (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (hB : 0 ≤ B) (F : ℝ → ℂ) (hf : ∀ t ∈ Icc 0 δ, (1 + t * W) ^ 3 * ‖F t‖ ≤ B) :
    let N := ‖∫ t in Icc 0 δ, t • F t‖
    W * N ≤ δ * B ∧ W ^ 2 * N ≤ B := by
  intro N
  have pos (t) (ht : t ∈ Icc 0 δ) : 0 < 1 + t * W := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg ht.1 hW)
  have hc : ContinuousOn (fun t => B / (1 + t * W) ^ 2) (Icc 0 δ) :=
    continuousOn_const.div ((continuousOn_const.add (continuousOn_id.mul
      continuousOn_const)).pow 2) fun t ht => pow_ne_zero _ (pos t ht).ne'
  have hder : ∀ t ∈ uIcc 0 δ, HasDerivAt (fun t => t * B / (1 + t * W)) (B / (1 + t * W) ^ 2) t := by
    rw [uIcc_of_le hδ]
    intro t ht
    convert! ((hasDerivAt_id' t).mul_const B).div
      (((hasDerivAt_id' t).mul_const W).const_add 1) (pos t ht).ne' using 1
    congr 1
    ring
  have key : W * N ≤ δ * B / (1 + δ * W) := calc
    _ = ‖∫ t in Icc 0 δ, W • t • F t‖ := by rw [integral_smul, norm_smul_of_nonneg hW]
    _ ≤ ∫ t in Icc 0 δ, B / (1 + t * W) ^ 2 := by
      apply norm_integral_le_of_norm_le (hc.integrableOn_compact isCompact_Icc)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_smul_of_nonneg hW, norm_smul_of_nonneg ht.1,
        le_div_iff₀ (pow_pos (pos t ht) 2)]
      calc
        _ = t * W * (1 + t * W) ^ 2 * ‖F t‖ := by
          rw [← mul_assoc W, mul_comm W t, mul_right_comm]
        _ ≤ (1 + t * W) ^ 3 * ‖F t‖ := by
          rw [pow_succ' _ 2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
            (norm_nonneg _)
        _ ≤ B := hf t ht
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ]
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hc.intervalIntegrable_of_Icc hδ)
  have h1 : 1 ≤ 1 + δ * W := le_add_of_nonneg_right (mul_nonneg hδ hW)
  refine ⟨key.trans (div_le_self (mul_nonneg hδ hB) h1), ?_⟩
  rw [sq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left key hW).trans
  rw [← mul_div_assoc, div_le_iff₀ (one_pos.trans_le h1)]
  rw [mul_left_comm W, mul_comm W B, mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB

lemma seg_bound : ∃ C : ℝ, 0 < C ∧ ∀ {δ}, δ ∈ Icc (0 : ℝ) 1 →
    ∀ {m} {f : V₃ → ℝ} {b : ℝ}, HBall m f b → ContDiff ℝ 1 f →
      HBall (m + 1) (seg a δ f) (δ * C * b) ∧
      HBall (m + 2) (seg a δ f) (C * b) := by
  obtain ⟨C, hC, h⟩ := decay a 3
  refine ⟨C, hC, fun {δ} hδ {m f b} hf hc => ?_⟩
  have key (n) := integrate_gain hδ.1 (Real.sqrt_nonneg (weight n))
    (mul_nonneg hC.le (norm_nonneg (coeff f n))) (fun t => coeff (av a t f) n)
    (fun _ ht => h ⟨ht.1, ht.2.trans hδ.2⟩ hc hf.periodic n)
  have hp := seg_periodic a (δ := δ) hf.periodic
  have hs := seg_cont a (δ := δ) hf.continuous
  constructor
  · apply gain (mul_nonneg hδ.1 hC.le) hf hp hs
    intro n
    rw [coeff_seg a hf.continuous, pow_one, mul_assoc]
    exact (key n).1
  · apply gain hC.le hf hp hs
    intro n
    rw [coeff_seg a hf.continuous]
    exact (key n).2

/-! ## Assembling the symmetric pair -/

open scoped Matrix.Norms.Elementwise

def scalar (F : Source) (x : V₃) := (F x).1

def vec (F : Source) (i : Idx) (x : V₃) := (F x).2 i

variable (δ) in
def H (i j : Idx) (f : V₃ → ℝ) := seg (a.second i j) δ f

/-- Momentum correction (denoted K in the introduction). -/
def mom (δ : ℝ) (F : Source) (i k : Idx) (x : V₃) : ℝ :=
  ∑ j,
    (H a δ i j (pd j (vec F k)) x +
     H a δ k j (pd j (vec F i)) x -
     H a δ i k (pd j (vec F j)) x)

def P (δ : ℝ) (F : Source) : Pair := fun x =>
  (Matrix.of fun i j => H a δ i j (scalar F) x,
   Matrix.of fun i k => mom a δ F i k x)

def B (δ : ℝ) (F : Source) : Source := fun x =>
  (av a.endpoint δ (scalar F) x, fun i => av a.endpoint δ (vec F i) x)

variable {F G : Source} {b c : ℝ} {m : ℕ}

lemma scalar_bound (h : HBall m F b) : HBall m (scalar F) b := h.fst

lemma vec_bound (h : HBall m F b) (i : Idx) : HBall m (vec F i) b := h.snd.apply i

lemma pd_comm6 (h : HBall 6 f b) (i j : Idx) :
    pd i (pd j f) = pd j (pd i f) := by
  have hc := h.contDiff_one (by decide)
  have hp (j) := (h.pd (by decide) (k := 5) le_rfl j).contDiff_one (by decide)
  refine eq_of_coeff_eq ((h.periodic.pd _).pd _) (pd_cont (hp j) i)
    ((h.periodic.pd _).pd _) (pd_cont (hp i) j) fun n => ?_
  rw [coeff_pd (hp j) (h.periodic.pd j), coeff_pd (hp i) (h.periodic.pd i),
    coeff_pd hc h.periodic, coeff_pd hc h.periodic, mul_left_comm]

/-- `D i f g`: f is differentiable with i-th partial g. -/
def D (i : Idx) (f g : V₃ → ℝ) : Prop :=
  Differentiable ℝ f ∧ pd i f = g

variable {l : Idx} {f' g' : V₃ → ℝ}

lemma D.add (hf : D l f f') (hg : D l g g') :
    D l (fun x => f x + g x) (fun x => f' x + g' x) :=
  ⟨hf.1.add hg.1, funext fun x => by rw [pd_fun_add (hf.1 x) (hg.1 x), hf.2, hg.2]⟩

lemma D.sub (hf : D l f f') (hg : D l g g') :
    D l (fun x => f x - g x) (fun x => f' x - g' x) :=
  ⟨hf.1.sub hg.1, funext fun x => by rw [pd_fun_sub (hf.1 x) (hg.1 x), hf.2, hg.2]⟩

lemma D.sum {f g : Idx → V₃ → ℝ} (h : ∀ i, D l (f i) (g i)) :
    D l (fun x => ∑ i, f i x) (fun x => ∑ i, g i x) :=
  ⟨Differentiable.fun_sum fun i _ => (h i).1, funext fun x => by
    simp_rw [pd_fun_sum (fun i _ => (h i).1 x), (h _).2]⟩

lemma D.matrix {f g : Idx → Idx → V₃ → ℝ} (h : ∀ i j, D l (f i j) (g i j)) :
    pd l (fun x => Matrix.of fun i j => f i j x) =
    (fun x => Matrix.of fun i j => g i j x) := by
  funext x
  simp_rw [pd_matrixOf (fun i j => (h i j).1 x), (h _ _).2]

lemma pd_bound (hf : HBall 6 f b) (j : Idx) : HBall 5 (pd j f) b :=
  hf.pd (by decide) le_rfl j

lemma H_d (hδ : δ ∈ Icc (0 : ℝ) 1) (hf : HBall 5 f b) (l i j : Idx) :
    D l (H a δ i j f) (H a δ i j (pd l f)) := by
  obtain ⟨_, _, h⟩ := seg_bound (a.second i j)
  have hc := hf.contDiff_one (by decide)
  have hs := (h hδ hf hc).2.contDiff_one (by decide)
  exact ⟨hs.differentiable one_ne_zero, pd_seg _ hc hf.periodic hs l⟩

lemma mom_d (hδ : δ ∈ Icc (0 : ℝ) 1) (hF : HBall 6 F b) (l i k : Idx) :
    D l (mom a δ F i k) (fun x => ∑ j,
      (H a δ i j (pd l (pd j (vec F k))) x +
       H a δ k j (pd l (pd j (vec F i))) x -
       H a δ i k (pd l (pd j (vec F j))) x)) := by
  have h v j := H_d a hδ (pd_bound (vec_bound hF v) j) l
  exact D.sum fun j => ((h k j i j).add (h i j k j)).sub (h j j i k)

lemma identity (ha : ∫ v in K, a.fn v = 1) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hF : HBall 6 F b) : L (P a δ F) = F - B a δ F := by
  funext x
  have scalar_id {f : V₃ → ℝ} (hf : HBall 6 f b) :
      ∑ i, ∑ j, H a δ i j (pd i (pd j f)) x = f x - av a.endpoint δ f x :=
    recover a ha hδ.1 (hf.contDiff_one (by decide))
      (fun j => (pd_bound hf j).contDiff_one (by decide)) x
  unfold L fst snd P
  apply Prod.ext
  · have hs := scalar_bound hF
    simp only [D.matrix (H_d a hδ (hs.lower (by decide)) _),
      D.matrix (H_d a hδ (pd_bound hs _) _), Matrix.of_apply]
    exact scalar_id hs
  · funext i
    have cancel :
        ∑ k, ∑ j, H a δ i j (pd k (pd j (vec F k))) x =
        ∑ k, ∑ j, H a δ i k (pd k (pd j (vec F j))) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [pd_comm6 (vec_bound hF k)]
    simp only [D.matrix (mom_d a hδ hF _), Matrix.of_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, cancel, add_sub_cancel_left]
    exact scalar_id (vec_bound hF i)

lemma P_sub (hF : HBall 6 F b) (hG : HBall 6 G c) :
    P a δ (F - G) = P a δ F - P a δ G := by
  have h (i k j l) :
      H a δ i k (pd j (vec (F - G) l)) =
      H a δ i k (pd j (vec F l)) - H a δ i k (pd j (vec G l)) := by
    have hf := vec_bound hF l
    have hg := vec_bound hG l
    have hd : pd j (vec (F - G) l) = pd j (vec F l) - pd j (vec G l) :=
      funext fun x => pd_sub ((hf.contDiff_one (by decide)).differentiable one_ne_zero x)
        ((hg.contDiff_one (by decide)).differentiable one_ne_zero x)
    rw [hd]
    exact seg_sub _ (pd_bound hf j).continuous (pd_bound hg j).continuous
  funext x
  apply Prod.ext
  · ext i j
    exact congrFun (seg_sub _ (scalar_bound hF).continuous (scalar_bound hG).continuous) x
  · ext i k
    change mom a δ (F - G) i k x = mom a δ F i k x - mom a δ G i k x
    unfold mom
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h, h, h]; simp only [Pi.sub_apply]; abel

lemma B_sub (hF : HBall 6 F b) (hG : HBall 6 G c) :
    B a δ (F - G) = B a δ F - B a δ G := by
  funext x
  exact Prod.ext (congrFun (av_sub _ (scalar_bound hF).continuous (scalar_bound hG).continuous) x)
    (funext fun i => congrFun (av_sub _ (vec_bound hF i).continuous (vec_bound hG i).continuous) x)

lemma H_symm (i j : Idx) : H a δ i j = H a δ j i := by
  unfold H
  rw [a.second_symm]

lemma P_symm : IsSymm (P a δ F) := by
  intro x
  constructor
  · ext i j
    change H a δ j i (scalar F) x = H a δ i j (scalar F) x
    rw [H_symm]
  · ext i k
    change mom a δ F k i x = mom a δ F i k x
    exact Finset.sum_congr rfl fun j _ => by rw [add_comm, H_symm a k i]

lemma P_zero {x : V₃} (h : ∀ v ∈ K, ∀ t ∈ Icc 0 δ, x - t • v ∉ tsupport F) :
    P a δ F x = 0 := by
  have hs {y} (hy : y ∉ tsupport F) : scalar F y = 0 :=
    congrArg Prod.fst (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
  have hv (j k) {y} (hy : y ∉ tsupport F) : pd j (vec F k) y = 0 := by
    have : vec F k =ᶠ[nhds y] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hy).fun_comp (fun p => p.2 k)
    rw [this.pd_eq, pd_zero]
  have hh (i k j l) : H a δ i k (pd j (vec F l)) x = 0 :=
    seg_zero _ fun _ ht _ hv' => hv j l (h _ hv' _ ht)
  apply Prod.ext
  · ext i j
    exact seg_zero _ fun _ ht _ hv' => hs (h _ hv' _ ht)
  · ext i k
    change mom a δ F i k x = 0
    exact Finset.sum_eq_zero fun j _ => by rw [hh, hh, hh, add_zero, sub_zero]

lemma B_zero {x : V₃} (h : ∀ v ∈ K, x - δ • v ∉ tsupport F) : B a δ F x = 0 := by
  have hv v hh := (notMem_tsupport_iff_eventuallyEq.mp (h v hh)).self_of_nhds
  exact Prod.ext (av_zero _ fun v hh => congrArg Prod.fst (hv v hh))
    (funext fun i => av_zero _ fun v hh => congrArg (fun p => p.2 i) (hv v hh))

lemma matrix_ball {f : Idx → Idx → V₃ → ℝ} (h : ∀ i j, HBall m (f i j) b) :
    HBall m (fun x => Matrix.of fun i j => f i j x) b := by
  change HBall m (fun x i j => f i j x) b
  exact HBall.pi fun i => HBall.pi (h i)

lemma P_assemble
    (hs : ∀ i j, HBall (m + 1) (H a δ i j (scalar F)) b)
    (hv : ∀ i k j l, HBall m (H a δ i k (pd j (vec F l))) b) :
    PairBall m (P a δ F) (9 * b) := by
  refine ⟨(matrix_ball hs).mono (by linarith only [(hs 0 0).nonneg]), matrix_ball fun i k => ?_⟩
  rw [show 9 * b = 3 * (b + b + b) by ring]
  exact hBall_sum3 fun j => ((hv i j j k).add (hv k j j i)).sub (hv i k j j)

lemma P_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ}, δ ∈ Icc (0 : ℝ) 1 → ∀ {m : ℕ}, 6 ≤ m →
      ∀ {F : Source} {b : ℝ}, HBall m F b →
        PairBall m (P a δ F) (δ * C * b) ∧
        PairBall (m + 1) (P a δ F) (C * b) := by
  choose c hc bound using fun i j => seg_bound (a.second i j)
  obtain ⟨C, hC⟩ := (finite_range (Function.uncurry c)).bddAbove
  have cle (i j) : c i j ≤ C := hC ⟨(i, j), rfl⟩
  refine ⟨9 * C, mul_pos (by norm_num) ((hc 0 0).trans_le (cle 0 0)), ?_⟩
  intro δ hδ m hm F b hF
  obtain _|m := m
  · omega
  have key {k : ℕ} (hk : 3 ≤ k) {f : V₃ → ℝ} (hf : HBall k f b) (i j) :
      HBall (k + 1) (H a δ i j f) (δ * C * b) ∧ HBall (k + 2) (H a δ i j f) (C * b) := by
    obtain ⟨h1, h2⟩ := bound i j hδ hf (hf.contDiff_one hk)
    exact ⟨h1.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cle i j) hδ.1)
        hf.nonneg), h2.mono (mul_le_mul_of_nonneg_right (cle i j) hf.nonneg)⟩
  have hk : 3 ≤ m + 1 := by omega
  have hs := key hk (scalar_bound hF)
  have hv i k j l := key (by omega) ((vec_bound hF l).pd hk le_rfl j) i k
  rw [mul_left_comm δ 9 C, mul_assoc 9, mul_assoc 9]
  exact ⟨P_assemble a (fun i j => (hs i j).1) (fun i k j l => (hv i k j l).1),
    P_assemble a (fun i j => (hs i j).2) (fun i k j l => (hv i k j l).2)⟩

lemma B_bound (hδ : δ ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Source} {b : ℝ}, HBall 6 F b →
      HBall m (B a δ F) (C * b) := by
  obtain ⟨C, hC, h⟩ := av_bound a.endpoint hδ m
  refine ⟨C, hC, fun {F b} hF => ?_⟩
  have key {f : V₃ → ℝ} (hf : HBall 6 f b) :=
    h (hf.lower (by decide)) (hf.contDiff_one (by decide))
  exact (key (scalar_bound hF)).prodMk_same (HBall.pi fun i => key (vec_bound hF i))

/-- For arbitrarily chosen (open) direction patch, an operator recovering the
constraints up to a smooth error. The operator moves support along segments;
it has small norm with loss of one derivative if we take short segments. The
smooth error is confined to the endpoints of the segments. -/
public theorem kernel (U : Set (V 3)) (hop : IsOpen U) (hne : U.Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
    ∃ (P : Source → Pair) (B : Source → Source), BasePair P B ∧
      ∀ {f : Source} {a : ℝ}, HBall 6 f a →
      L (P f) = f - B f ∧
      PairBall 6 (P f) (ε * a) ∧
      (∀ x, P f x ≠ 0 → ∃ v ∈ U, ∃ t ∈ Icc 0 δ, x - t • v ∈ tsupport f) ∧
      (∀ x, B f x ≠ 0 → ∃ v ∈ U, x - δ • v ∈ tsupport f) := by
  obtain ⟨K, hK, a, ha⟩ := exists_kernel hop hne
  obtain ⟨C, hC, h⟩ := P_bound a
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, Ioc_mem_nhdsGT (div_pos hε hC)] with δ hδ hδε
  have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  refine ⟨P a δ, B a δ, ⟨P_sub a, B_sub a, fun _ => P_symm a,
    fun _ hm => ⟨C, hC, fun hf => (h hδ' hm hf).2⟩, fun m _ => B_bound a hδ m⟩, ?_⟩
  intro f b hf
  refine ⟨identity a ha hδ' hf, (h hδ' le_rfl hf).1.mono
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hδε.2) hf.nonneg), ?_, ?_⟩
  · intro x hx
    by_contra! hn
    exact hx (P_zero a fun v hv => hn v (hK hv))
  · intro x hx
    by_contra! hn
    exact hx (B_zero a fun v hv => hn v (hK hv))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Segments
