module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.KernelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BallCoord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BallOps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffReal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Gaussian Bogovskii kernel

For analytic correction (Zd4). We specialize to a Gaussian weight as well
as Gaussian test kernel. The crucial weighted bound for the double-divergence
inverse survives **one derivative**, in particular on thin complex tubes
(no narrowing). We prove it here for the relevant integral operators,
including those giving derivatives via integration by parts.

Also proves real weighted derivative bounds, to use on the slice without
Cauchy losses.

Main results (scalar):

* `tube_estimate` and `real_estimate` for operator `pot` and its
  formal gradient `grad`.
* `pd_pot`, correctness of the gradient, using `Input.pd_A_one`
  (integration by parts).
* `double_div`, input recovered modulo Gaussian moments defect,
  using `Input.div` (integrated transport).

The idea: for input f and auxiliary Gaussian σ of mass 1, the
interpolation

    R(t, x) = ∫ σ(x + (1 − t)v) f(x − tv) dv

has R(0) = f, R(1) = σ ∫ f. A time derivative becomes a spatial
divergence with insertion of −v. Taylor with integral remainder,
f = R(1) − R′(1) + ∫₀¹ t R″(t) dt, is just the identity wanted.
We thus estimate the operator integrating more generally with a
quadratic test polynomial in v, and σ replaced also by derivatives.

Then use scalar double-divergence recovery also for symmetric
divergence recovery via the first derivatives, in the standard
polarized combination. Establish computability via `eff_integral`
and assemble the contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

noncomputable section

section
namespace Bog

open MeasureTheory Set Filter
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed FastC

/-! ## Differentiating under integral signs -/

section

variable {α E F : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem meas_deriv {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 E]
    {f : α → E → F} {D : α → E →L[𝕜] F} {x : E}
    (hm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun a => f a z) μ)
    (hd : ∀ᵐ a ∂μ, HasFDerivAt (f a) (D a) x) : AEStronglyMeasurable D μ := by
  classical
  have mv (v : E) : AEStronglyMeasurable (fun a => D a v) μ := by
    obtain ⟨s, hs, h⟩ := eventually_iff_exists_mem.mp hm
    let g (a : α) (z : E) := if z ∈ s then f a z else 0
    have mg (z : E) : AEStronglyMeasurable (fun a => g a z) μ := by
      unfold g; split
      · exact h z ‹_›
      · exact aestronglyMeasurable_const
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : 𝕜))
      (fun t => ((mg (x + t⁻¹⁻¹ • v)).sub (mg x)).const_smul t⁻¹) ?_
    exact hd.mono fun a ha =>
      (ha.congr_of_eventuallyEq (f₁ := g a) (mem_of_superset hs fun _ h => ite_eq_left h)).lim v
        (c := (·⁻¹)) tendsto_norm_inv_nhdsNE_zero_atTop
  let b := Module.finBasis 𝕜 E
  let R i := ContinuousLinearMap.smulRightL 𝕜 E F (b.coord i).toContinuousLinearMap
  have : D = fun a => ∑ i, R i (D a (b i)) := by
    ext a v
    rw [sum_apply]
    have e := congrArg (D a) (b.sum_repr v)
    rw [map_sum] at e; simp only [map_smul] at e
    exact e.symm
  rw [this]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (R i).continuous.comp_aestronglyMeasurable (mv _)

open Metric in
theorem hol_integral [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedSpace ℂ F]
    {s : Set E} (hs : IsOpen s)
    {f : α → E → F} {B : α → ℝ}
    (hm : ∀ z ∈ s, AEStronglyMeasurable (fun a => f a z) μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableOn ℂ (f a) s)
    (hB : Integrable B μ)
    (hb : ∀ᵐ a ∂μ, ∀ z ∈ s, ‖f a z‖ ≤ B a) :
    DifferentiableOn ℂ (fun z => ∫ a, f a z ∂μ) s := by
  intro x hx
  obtain ⟨d, dpos, sub⟩ := Metric.isOpen_iff.mp hs x hx
  have fmx := (hs.eventually_mem hx).mono hm
  have sub' : ball x (d / 2) ⊆ s :=
    (ball_subset_ball (half_le_self dpos.le)).trans sub
  let DF z a := fderiv ℂ (f a) z
  have hD : ∀ᵐ a ∂μ, ∀ z ∈ s, HasFDerivAt (f a) (DF z a) z :=
    hd.mono fun _ ha _ hz => (ha.differentiableAt (hs.mem_nhds hz)).hasFDerivAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := DF) (ball_mem_nhds x (half_pos dpos)) fmx
    (hB.mono' (hm x hx) (hb.mono fun _ h => h x hx))
    (meas_deriv fmx (hD.mono fun _ h => h x hx)) ?_
    ((hB.const_mul 2).div_const (d / 2))
    (hD.mono fun _ h z hz => h z (sub' hz))).differentiableAt.differentiableWithinAt
  filter_upwards [hd, hb] with a h1 h2 z hz
  have sub'' : ball z (d / 2) ⊆ s :=
    (ball_subset_ball' ((add_le_add_right (mem_ball.mp hz).le _).trans_eq
      (add_halves d))).trans sub
  exact Holo.norm_fderiv_le (half_pos dpos) (h1.mono sub'') fun y hy => h2 y (sub'' hy)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Integrably dominated family with derivatives through order `k`. -/
structure Layer (k : ℕ) (μ : Measure α) (f : α → E → F) : Prop where
  meas (x) : AEStronglyMeasurable (fun a => f a x) μ
  cd : ∀ᵐ a ∂μ, ContDiff ℝ k (f a)
  bound : ∃ B, Integrable B μ ∧ ∀ᵐ a ∂μ, ∀ x, jnorm k (f a) x ≤ B a

namespace Layer
variable {k : ℕ} {f : α → E → F}

theorem norm_ae (h : Layer k μ f) :
    ∃ B, Integrable B μ ∧ ∀ᵐ a ∂μ, ∀ x, ‖f a x‖ ≤ B a :=
  let ⟨B, hB, hb⟩ := h.bound
  ⟨B, hB, hb.mono fun _ hb x => (norm_le_jnorm ..).trans (hb x)⟩

theorem int (h : Layer k μ f) (x) : Integrable (fun a => f a x) μ :=
  let ⟨_, hB, hb⟩ := h.norm_ae
  hB.mono' (h.meas x) (hb.mono fun _ hb => hb x)

theorem has (h : Layer (k + 1) μ f) :
    ∀ᵐ a ∂μ, ∀ x, HasFDerivAt (f a) (fderiv ℝ (f a) x) x :=
  h.cd.mono fun _ h x => (h.differentiable (by simp) x).hasFDerivAt

variable [FiniteDimensional ℝ E]

theorem next (h : Layer (k + 1) μ f) :
    Layer k μ (fun a => fderiv ℝ (f a)) :=
  let ⟨B, hB, hb⟩ := h.bound
  ⟨fun x => meas_deriv (Eventually.of_forall h.meas) (h.has.mono fun _ hd => hd x),
    h.cd.mono (fun _ hc => hc.fderiv_right (by simp)),
    B, hB, hb.mono fun _ hb x => jnorm_fderiv_le.trans (hb x)⟩

theorem diff (h : Layer (k + 1) μ f) (x) :
    HasFDerivAt (fun y => ∫ a, f a y ∂μ) (∫ a, fderiv ℝ (f a) x ∂μ) x :=
  let ⟨_, hB, hb⟩ := h.next.norm_ae
  hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y a => fderiv ℝ (f a) y) univ_mem (Eventually.of_forall h.meas)
    (h.int x) (h.next.meas x) (hb.mono fun _ h y _ => h y) hB
    (h.has.mono fun _ h y _ => h y)

theorem fderiv_int (h : Layer (k + 1) μ f) :
    fderiv ℝ (fun y => ∫ a, f a y ∂μ) = fun x => ∫ a, fderiv ℝ (f a) x ∂μ :=
  funext fun x => (h.diff x).fderiv

theorem regular (h : Layer k μ f) : ContDiff ℝ k (fun y => ∫ a, f a y ∂μ) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨_, hB, hb⟩ := h.norm_ae
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_of_dominated h.meas (fun x => hb.mono fun _ h => h x) hB
      (h.cd.mono fun _ h => h.continuous)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv, h.fderiv_int]
    exact ⟨fun x => (h.diff x).differentiableAt, by simp, ih h.next⟩

/-- For bounds we can use a *different*, pointwise majorant. -/
theorem jle (h : Layer k μ f) (x) {B : α → ℝ}
    (hB : Integrable B μ) (hb : ∀ᵐ a ∂μ, jnorm k (f a) x ≤ B a) :
    jnorm k (fun y => ∫ a, f a y ∂μ) x ≤ ∫ a, B a ∂μ := by
  induction k generalizing F with
  | zero =>
    simp only [jnorm_zero] at hb ⊢
    exact norm_integral_le_of_norm_le hB hb
  | succ k ih =>
    rw [jnorm_succ', h.fderiv_int]
    exact max_le
      (norm_integral_le_of_norm_le hB (hb.mono fun _ ha => (norm_le_jnorm ..).trans ha))
      (ih h.next (hb.mono fun _ ha => jnorm_fderiv_le.trans ha))

end Layer

variable {f : α → V 3 → F}

theorem Layer.int_pd (h : Layer 1 μ f) (i x) :
    Integrable (fun a => pd i (f a) x) μ :=
  ((Layer.next (k := 0) h).int x).apply_continuousLinearMap _

theorem Layer.pd_int (h : Layer 1 μ f) (i x) :
    pd i (fun y => ∫ a, f a y ∂μ) x = ∫ a, pd i (f a) x ∂μ := by
  rw [pd, Layer.fderiv_int (k := 0) h]
  exact ContinuousLinearMap.integral_apply ((Layer.next (k := 0) h).int x) _

end

/-! ## Weight estimates

`env t x v` is the envelope for all integrands. Globally dominated by an
integrable Gaussian in `v`. The sharp weighted bound uses a shifted Gaussian
in `v`, and cancellation between quadratic growth from the moment and
decay from integration in `t`.
-/

theorem int_wt {q : ℝ} (h : q < 0) : Integrable (wt q) := by
  have e : wt q = fun x => ∏ i, Real.exp (- -q * x i ^ 2) := by
    funext x
    rw [wt, rSq, Finset.mul_sum, Real.exp_sum, neg_neg]
  rw [e]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (neg_pos.mpr h))

def pwt (x : V 3) : ℝ := rSq x + 1

theorem one_le_pwt (x) : 1 ≤ pwt x := le_add_of_nonneg_left (rSq_nonneg x)

theorem pwt_nonneg (x) : 0 ≤ pwt x := zero_le_one.trans (one_le_pwt x)

theorem norm_le_pwt (x) : ‖x‖ ≤ pwt x := norm_le_rSq_add_one x

theorem cont_pwt : Continuous pwt := continuous_rSq.add continuous_const

def G (v : V 3) : ℝ := pwt v * wt (-1 / 16) v

theorem G_nonneg (v) : 0 ≤ G v := mul_nonneg (pwt_nonneg v) (wt_nonneg _ _)

theorem int_pwt_pow (n : ℕ) {q : ℝ} (hq : q < 0) :
    Integrable (fun x => pwt x ^ n * wt q x) := by
  induction n generalizing q with
  | zero => simpa using int_wt hq
  | succ n ih =>
    have h : q / 2 < 0 := div_neg_of_neg_of_pos hq zero_lt_two
    have c := (cont_pwt.pow (n + 1)).mul (continuous_wt q)
    refine ((ih h).mul_const (1 / -(q / 2) + 1)).mono' c.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (pwt_nonneg _) _) (wt_nonneg _ _))]
    have e : wt q x = wt (q / 2) x * wt (q / 2) x := by rw [← wt_add, add_halves]
    rw [pow_succ, e, mul_mul_mul_comm, mul_comm (pwt x) (wt _ _)]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pow_nonneg (pwt_nonneg _) _) (wt_nonneg _ _))
    rw [pwt, mul_add, mul_one]
    exact add_le_add (wt_mul_rSq_le h x) ((wt_mono h.le x).trans_eq (wt_zero x))

theorem int_G : Integrable G := by
  unfold G
  simpa using int_pwt_pow 1 (by norm_num : (-1 / 16 : ℝ) < 0)

theorem int_pwt_G : Integrable (fun v => pwt v * G v) := by
  simpa [G, pow_two, mul_assoc] using int_pwt_pow 2 (by norm_num : (-1 / 16 : ℝ) < 0)

def env (t : ℝ) (x v : V 3) : ℝ :=
  pwt v * (wt (-2) (x + (1 - t) • v) * wt (-1) (x + (-t) • v))

theorem rsub (y z) :
    rSq (y - z) ≤ 2 * (rSq y + rSq z) := by
  rw [rSq, rSq, rSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [Pi.sub_apply]
    linarith only [sq_nonneg (y i + z i)]

theorem rv (t : ℝ) (x v : V 3) :
    rSq v ≤ 2 * (rSq (x + (1 - t) • v) + rSq (x + (-t) • v)) := by
  have h := rsub (x + (1 - t) • v) (x + (-t) • v)
  rw [add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add, sub_add_cancel,
    one_smul] at h
  exact h

theorem env_nonneg (t x v) : 0 ≤ env t x v :=
  mul_nonneg (pwt_nonneg v) (mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _))

theorem env_le (t x v) : env t x v ≤ G v := by
  refine mul_le_mul_of_nonneg_left ?_ (pwt_nonneg v)
  unfold wt
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [rv t x v, rSq_nonneg (x + (1 - t) • v), rSq_nonneg (x + (-t) • v)]

theorem rx {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x v : V 3) :
    rSq x ≤ (1 - t) * rSq (x + (-t) • v) + t * rSq (x + (1 - t) • v) := by
  rw [rSq, rSq, rSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (v i))]

theorem rxv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x v : V 3) :
    rSq (x + v) ≤ 2 * (rSq (x + (1 - t) • v) + t * rSq v) := by
  have h := rsub (x + (1 - t) • v) ((-t) • v)
  rw [add_sub_assoc, ← sub_smul, sub_neg_eq_add, sub_add_cancel,
    one_smul, rSq_smul, neg_sq] at h
  have h2 : t ^ 2 ≤ t := by
    rw [pow_two]; exact mul_le_of_le_one_right ht.1 ht.2
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (rSq_nonneg v))) zero_le_two)

theorem alg {t X V W Y Z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (y : 0 ≤ Y) (z : 0 ≤ Z)
    (x : X ≤ (1 - t) * Z + t * Y) (v : V ≤ 2 * (Y + Z)) (w : W ≤ 2 * (Y + t * V)) :
    X + (-2 * Y + -1 * Z) ≤ -(X / 16) * t + -1 / 16 * W := by
  have ty := mul_le_of_le_one_left y ht.2
  have tz := mul_nonneg ht.1 z
  have x' : X ≤ Z + Y := by linarith only [x, ty, tz]
  linarith only [x, y, ty, tz, w, mul_le_mul_of_nonneg_left v ht.1,
    mul_le_mul_of_nonneg_left x' ht.1]

def decay (x : V 3) (t : ℝ) :=
  (2 * pwt x) * Real.exp (-(rSq x / 16) * t)

theorem sharp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x v) :
    wt 1 x * env t x v ≤ decay x t * G (x + v) := by
  rw [env, decay, G, mul_left_comm, mul_mul_mul_comm (2 * pwt x)]
  apply mul_le_mul
  · have h := rsub (x + v) x
    rw [add_sub_cancel_left] at h
    unfold pwt
    linarith only [h, mul_nonneg (rSq_nonneg x) (rSq_nonneg (x + v))]
  · simp only [wt, one_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (alg ht (rSq_nonneg _) (rSq_nonneg _)
      (rx ht x v) (rv t x v) (rxv ht x v))
  · unfold wt; positivity
  · exact mul_nonneg (mul_nonneg zero_le_two (pwt_nonneg _)) (pwt_nonneg _)

abbrev dt : Measure ℝ := volume.restrict (Ioc 0 1)

theorem ae_dt : ∀ᵐ t ∂dt, t ∈ Icc (0 : ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

theorem int_dt {f : ℝ → ℝ} (h : Continuous f) : Integrable f dt :=
  h.integrableOn_Ioc

attribute [local fun_prop] cont_pwt continuous_wt

theorem cont_env (t x) : Continuous (env t x) :=
  by unfold env; fun_prop

theorem int_env (t x) : Integrable (env t x) :=
  int_G.mono' (cont_env t x).aestronglyMeasurable (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (env_nonneg ..)]; exact env_le ..)

def cost (t x) := ∫ v, env t x v

def fee := ∫ v, G v

theorem fee_nonneg : 0 ≤ fee := integral_nonneg G_nonneg

theorem cost_le (t x) : cost t x ≤ fee :=
  integral_mono (int_env t x) int_G (env_le t x)

theorem int_cost (x) : Integrable (fun t => cost t x) dt :=
  int_dt (continuous_of_dominated (fun t => (cont_env t x).aestronglyMeasurable)
    (fun t => ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (env_nonneg ..)]; exact env_le t x v)
    int_G (ae_of_all _ fun v => by unfold env; fun_prop))

theorem ftc {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t) (hi : Integrable g dt) :
    ∫ t, g t ∂dt = f 1 - f 0 := by
  have e : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) e
  rw [intervalIntegral.integral_of_le zero_le_one] at this
  exact this

theorem int_decay (x) : Integrable (decay x) dt :=
  int_dt (by unfold decay; fun_prop)

theorem int_decay_le (x) : ∫ t, decay x t ∂dt ≤ 34 := by
  let a := -(rSq x / 16)
  let f t := 2 * t - 32 * Real.exp (a * t)
  let g t := 2 * 1 - 32 * (Real.exp (a * t) * (a * 1))
  have hd (t) : HasDerivAt f (g t) t :=
    ((hasDerivAt_id' t).const_mul 2).sub
      (((hasDerivAt_id' t).const_mul a).exp.const_mul 32)
  have hi : Integrable g dt := int_dt (by unfold g; fun_prop)
  have ha : a ≤ 0 := neg_nonpos.mpr (div_nonneg (rSq_nonneg _) (by norm_num))
  calc
    _ ≤ ∫ t, g t ∂dt := integral_mono_ae (int_decay x) hi (ae_dt.mono fun t ht => by
      have h : Real.exp (a * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht.1)
      unfold g decay pwt
      unfold a at h ⊢
      linarith only [h])
    _ = _ := ftc hd hi
    _ ≤ _ := by
      simp only [f, mul_zero, mul_one, Real.exp_zero]
      linarith only [Real.exp_pos a]

theorem sharp_cost (x) : wt 1 x * (∫ t, cost t x ∂dt) ≤ 34 * fee := by
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right (int_decay_le x) fee_nonneg)
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_mono_ae ((int_cost x).const_mul _) ((int_decay x).mul_const _)
    (ae_dt.mono fun t ht => ?_)
  change wt 1 x * cost t x ≤ decay x t * fee
  rw [cost, fee, ← integral_add_left_eq_self G x, ← integral_const_mul,
    ← integral_const_mul]
  exact integral_mono ((int_env t x).const_mul _) ((int_G.comp_add_left x).const_mul _)
    (sharp ht x)

theorem sharp_end {x c w} (hc : 0 ≤ c) (hw : w ≤ ∫ t, c * cost t x ∂dt) :
    wt 1 x * w ≤ (34 * fee) * c := by
  refine (mul_le_mul_of_nonneg_left hw (wt_nonneg _ _)).trans ?_
  rw [integral_const_mul, mul_left_comm, mul_comm (34 * fee)]
  exact mul_le_mul_of_nonneg_left (sharp_cost x) hc

theorem peel {x q w c} (h : wt q x * w ≤ c) : w ≤ c * wt (-q) x := by
  rw [mul_comm c]
  nth_rw 1 [← one_mul w, ← wt_zero x, ← neg_add_cancel q, wt_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (wt_nonneg _ _)

/-! ## The transforms -/

local notation "Scalar" => (V 3 → ℝ)

def raw (p σ f : Scalar) (t : ℝ) (v x : V 3) : ℝ :=
  p v * (σ (x + (1 - t) • v) * f (x + (-t) • v))

def R (p σ f : Scalar) (t : ℝ) (x : V 3) := ∫ v, raw p σ f t v x

def tick (n : ℕ) (t : ℝ) := t ^ n

def A (n : ℕ) (p σ f : Scalar) (x : V 3) := ∫ t, tick n t * R p σ f t x ∂dt

structure Test (p : Scalar) : Prop where
  cont : Continuous p
  bound (v) : ‖p v‖ ≤ pwt v

variable {p σ f : Scalar} {k : ℕ} {a b : ℝ}

theorem cont_tick (n) : Continuous (tick n) := continuous_id'.pow _

theorem tick_le (n) {t} (ht : t ∈ Icc (0 : ℝ) 1) : ‖tick n t‖ ≤ 1 := by
  rw [tick, Real.norm_of_nonneg (pow_nonneg ht.1 _)]
  exact pow_le_one₀ ht.1 ht.2

/-! ### Real derivative estimates -/

structure Input (k : ℕ) (p σ f : Scalar) (b a : ℝ) : Prop where
  test : Test p
  s : CBall 2 k σ b
  f : CBall 1 k f a

namespace Input
variable (h : Input k p σ f b a)
include h

theorem nn : 0 ≤ 2 ^ k * b * a :=
  mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) h.s.nonneg) h.f.nonneg

theorem cont_raw (t x) : Continuous (fun v => raw p σ f t v x) := by
  have cp := h.test.cont
  have cs := h.s.contDiff.continuous
  have cf := h.f.contDiff.continuous
  unfold raw; fun_prop

theorem cd_raw (t v) : ContDiff ℝ k (raw p σ f t v) :=
  contDiff_const.mul ((h.s.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (h.f.contDiff.comp (contDiff_id.add contDiff_const)))

theorem jraw (t v x) :
    jnorm k (raw p σ f t v) x ≤ (2 ^ k * b * a) * env t x v := by
  let y := (1 - t) • v
  let z := (-t) • v
  have cs : ContDiff ℝ k (fun w => σ (w + y)) :=
    h.s.contDiff.comp (contDiff_id.add contDiff_const)
  have cf : ContDiff ℝ k (fun w => f (w + z)) :=
    h.f.contDiff.comp (contDiff_id.add contDiff_const)
  change jnorm k ((p v) • (fun w => σ (w + y) * f (w + z))) x ≤ _
  rw [jnorm_const_smul _ (cs.mul cf).contDiffAt]
  calc
    _ ≤ pwt v * (2 ^ k * jnorm k σ (x + y) * jnorm k f (x + z)) :=
      mul_le_mul (h.test.bound v) (by
        rw [← jnorm_comp_add_right, ← jnorm_comp_add_right k f]
        exact jnorm_mul cs.contDiffAt cf.contDiffAt)
        (jnorm_nonneg ..) (pwt_nonneg _)
    _ ≤ pwt v * (2 ^ k * (b * wt (-2) (x + y)) * (a * wt (-1) (x + z))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (peel (h.s.jbound _)) (pow_nonneg zero_le_two _))
        (peel (h.f.jbound _)) (jnorm_nonneg ..)
        (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg h.s.nonneg (wt_nonneg _ _))))
        (pwt_nonneg _)
    _ = _ := by unfold y z env; ac_rfl

theorem jraw_G (t v x) : jnorm k (raw p σ f t v) x ≤ (2 ^ k * b * a) * G v :=
  (h.jraw t v x).trans (mul_le_mul_of_nonneg_left (env_le ..) h.nn)

theorem raw_G (t v x) : ‖raw p σ f t v x‖ ≤ (2 ^ k * b * a) * G v :=
  (norm_le_jnorm ..).trans (h.jraw_G ..)

theorem inner (t) : Layer k volume (raw p σ f t) :=
  ⟨fun x => (h.cont_raw t x).aestronglyMeasurable, ae_of_all _ (h.cd_raw t),
    _, int_G.const_mul _, ae_of_all _ (h.jraw_G t)⟩

theorem int_raw (t x) : Integrable (fun v => raw p σ f t v x) :=
  (h.inner t).int x

theorem cont_R (x) : Continuous (fun t => R p σ f t x) := by
  refine continuous_of_dominated (fun t => (h.inner t).meas x)
    (fun t => ae_of_all _ fun v => h.raw_G t v x) (int_G.const_mul _) (ae_of_all _ fun v => ?_)
  have cs := h.s.contDiff.continuous
  have cf := h.f.contDiff.continuous
  unfold raw; fun_prop

theorem cd_R (t) : ContDiff ℝ k (R p σ f t) := (h.inner t).regular

theorem jR (t x) : jnorm k (R p σ f t) x ≤ (2 ^ k * b * a) * cost t x := by
  rw [cost, ← integral_const_mul]
  exact (h.inner t).jle x ((int_env t x).const_mul _) (ae_of_all _ fun v => h.jraw t v x)

theorem jtick (n) {t} (ht : t ∈ Icc (0 : ℝ) 1) (x) :
    jnorm k (fun y => tick n t * R p σ f t y) x ≤ (2 ^ k * b * a) * cost t x := by
  change jnorm k (tick n t • R p σ f t) x ≤ _
  rw [jnorm_const_smul _ (h.cd_R t).contDiffAt]
  exact (mul_le_of_le_one_left (jnorm_nonneg ..) (tick_le n ht)).trans (h.jR t x)

theorem outer (n) : Layer k dt (fun t x => tick n t * R p σ f t x) :=
  ⟨fun x => ((cont_tick n).mul (h.cont_R x)).aestronglyMeasurable,
    ae_of_all _ (fun t => contDiff_const.mul (h.cd_R t)),
    _, integrable_const _, ae_dt.mono fun t ht x => (h.jtick n ht x).trans
      (mul_le_mul_of_nonneg_left (cost_le t x) h.nn)⟩

theorem int_tick (n x) : Integrable (fun t => tick n t * R p σ f t x) dt :=
  (h.outer n).int x

theorem jA (n x) :
    wt 1 x * jnorm k (A n p σ f) x ≤ (34 * fee) * (2 ^ k * b * a) :=
  sharp_end h.nn ((h.outer n).jle x ((int_cost x).const_mul _)
    (ae_dt.mono fun _ ht => h.jtick n ht x))

end Input

theorem Input.pd_R (h : Input 1 p σ f b a) (t i x) :
    pd i (R p σ f t) x = ∫ v, pd i (raw p σ f t v) x :=
  (h.inner t).pd_int i x

theorem Input.int_tick_pd (h : Input 1 p σ f b a) (n i x) :
    Integrable (fun t => tick n t * pd i (R p σ f t) x) dt := by
  simpa only [pd_const_mul] using (h.outer n).int_pd i x

theorem Input.pd_A (h : Input 1 p σ f b a) (n i x) :
    pd i (A n p σ f) x = ∫ t, tick n t * pd i (R p σ f t) x ∂dt := by
  unfold A
  rw [(h.outer n).pd_int]
  simp only [pd_const_mul]

theorem Input.A_sub (h : Input k p σ f b a) {g a'} (h' : Input k p σ g b a') (n) :
    A n p σ (f - g) = A n p σ f - A n p σ g := by
  funext x
  simp only [Pi.sub_apply, A]
  rw [← integral_sub (h.int_tick n x) (h'.int_tick n x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← mul_sub, R, R, R, ← integral_sub (h.int_raw t x) (h'.int_raw t x)]
  simp only [raw, Pi.sub_apply, mul_sub]

/-! ### Tube estimate -/

theorem mem_add {r z} (h : z ∈ tube r) (w) : z + cpx w ∈ tube r := by
  simpa [tube] using h

theorem A_tBall {r} (hp : Test p) (hs : TBall embR 2 r σ b)
    (hf : TBall embR 1 r f a) (n) :
    TBall embR 1 r (A n p σ f) ((34 * fee) * (b * a)) := by
  obtain ⟨S, hS, bS⟩ := hs.ext
  obtain ⟨F, hF, bF⟩ := hf.ext
  have nn := mul_nonneg hs.nonneg hf.nonneg

  -- Inner integrand on the tube.
  let u (t : ℝ) (v : V 3) (z : Vc) :=
    (p v : ℂ) * (S (z + cpx ((1 - t) • v)) * F (z + cpx ((-t) • v)))
  have bu t v z (hz : z ∈ tube r) : ‖u t v z‖ ≤ b * a * env t (real z) v := by
    unfold u
    rw [norm_mul, norm_mul, Complex.norm_real]
    refine (mul_le_mul (hp.bound v) (mul_le_mul
      (peel (bS _ (mem_add hz _))) (peel (bF _ (mem_add hz _)))
      (norm_nonneg _) (mul_nonneg hs.nonneg (wt_nonneg _ _)))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pwt_nonneg _)).trans_eq ?_
    rw [map_add, map_add, real_cpx, real_cpx]
    unfold env; ac_rfl
  have bu' t v z hz := (bu t v z hz).trans (mul_le_mul_of_nonneg_left (env_le ..) nn)
  have cu z (hz : z ∈ tube r) : Continuous (fun tv : ℝ × V 3 => u tv.1 tv.2 z) := by
    unfold u
    refine (Complex.continuous_ofReal.comp (hp.cont.comp continuous_snd)).mul (Continuous.mul ?_ ?_)
    · exact hS.diff.continuousOn.comp_continuous (by fun_prop) (fun _ => mem_add hz _)
    · exact hF.diff.continuousOn.comp_continuous (by fun_prop) (fun _ => mem_add hz _)
  have mu t z hz : AEStronglyMeasurable (fun v => u t v z) volume :=
    ((cu z hz).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have du t v : DifferentiableOn ℂ (u t v) (tube r) :=
    ((hS.diff.comp (differentiableOn_id.add_const _) (fun _ hz => mem_add hz _)).mul
      (hF.diff.comp (differentiableOn_id.add_const _) (fun _ hz => mem_add hz _))).const_mul _
  have eu t v x : u t v (cpx x) = (raw p σ f t v x : ℂ) := by
    unfold u raw
    rw [← map_add, ← map_add, hS.eq, hF.eq, Complex.ofReal_mul, Complex.ofReal_mul]
    rfl

  -- Outer integrand.
  let w t z := (tick n t : ℂ) * ∫ v, u t v z
  have bw t (ht : t ∈ Icc (0 : ℝ) 1) z (hz : z ∈ tube r) :
      ‖w t z‖ ≤ b * a * cost t (real z) := by
    rw [cost, ← integral_const_mul]
    unfold w
    rw [norm_mul, Complex.norm_real]
    refine (mul_le_of_le_one_left (norm_nonneg _) (tick_le n ht)).trans ?_
    exact norm_integral_le_of_norm_le ((int_env _ _).const_mul _)
      (ae_of_all _ fun v => bu t v z hz)
  have cw z (hz : z ∈ tube r) : Continuous (fun t => w t z) :=
    (Complex.continuous_ofReal.comp (cont_tick n)).mul
      (continuous_of_dominated (fun t => mu t z hz)
        (fun t => ae_of_all _ fun v => bu' t v z hz) (int_G.const_mul _)
        (ae_of_all _ fun v => (cu z hz).comp (continuous_id.prodMk continuous_const)))
  have dw t : DifferentiableOn ℂ (w t) (tube r) :=
    (hol_integral (isOpen_tube _) (mu t) (ae_of_all _ (du t))
      (int_G.const_mul _) (ae_of_all _ (bu' t))).const_mul _

  refine ⟨hf.pos, fun z => ∫ t, w t z ∂dt, ⟨?_, ?_⟩, ?_⟩
  · intro x
    change (∫ t, w t (cpx x) ∂dt) = (A n p σ f x : ℂ)
    rw [A, ← integral_complex_ofReal]
    simp only [w, eu, integral_complex_ofReal, Complex.ofReal_mul, R]
  · exact hol_integral (isOpen_tube _) (fun z hz => (cw z hz).aestronglyMeasurable)
      (ae_of_all _ dw) (integrable_const (b * a * fee))
      (ae_dt.mono fun t ht z hz =>
        (bw t ht z hz).trans (mul_le_mul_of_nonneg_left (cost_le ..) nn))
  · exact fun z hz => sharp_end nn
      (norm_integral_le_of_norm_le ((int_cost _).const_mul _)
        (ae_dt.mono fun t ht => bw t ht z hz))

theorem A_tBound (hp : Test p) (hs : TBound embR 2 σ) (hf : TBound embR 1 f) (n) :
    TBound embR 1 (A n p σ f) := by
  obtain ⟨_, ⟨_, hs⟩, _, hf⟩ := (hs.eventually_ball.and hf.eventually_ball).exists
  exact (A_tBall hp hs hf n).toTBound

theorem Input.cBall (h : Input k p σ f b a) (hs : TBound embR 2 σ)
    (hf : TBound embR 1 f) (n) :
    CBall 1 k (A n p σ f) ((34 * fee) * (2 ^ k * b * a)) :=
  CBall.of_jbound (A_tBound h.test hs hf n).smooth (h.jA n)

theorem cBall₀_of_tBall {q r} (h : TBall embR q r f a) : CBall q 0 f a :=
  CBall.mk_zero h.smooth h.value

theorem A_sub (hp : Test p) (hs : TBound embR 2 σ)
    {g} (hf : TBound embR 1 f) (hg : TBound embR 1 g) (n) :
    A n p σ (f - g) = A n p σ f - A n p σ g :=
  let ⟨_, _, hs⟩ := hs
  let ⟨_, _, hf⟩ := hf
  let ⟨_, _, hg⟩ := hg
  Input.A_sub ⟨hp, cBall₀_of_tBall hs, cBall₀_of_tBall hf⟩
    ⟨hp, cBall₀_of_tBall hs, cBall₀_of_tBall hg⟩ n

/-! ## Transport identity -/

namespace Input
variable (h : Input 1 p σ f b a) {q : Fin 3 → Scalar}
include h

theorem change {p'} (hp' : Test p') : Input 1 p' σ f b a :=
  ⟨hp', h.s, h.f⟩

theorem transport_v
    (hq : ∀ j v, q j v = v j * p v) (v x t) :
    HasDerivAt (fun s => raw p σ f s v x)
      (-(∑ j, pd j (raw (q j) σ f t v) x)) t := by
  -- Translate x instead of varying time.
  let y s := x + (t - s) • v
  have dy : HasDerivAt y (-v) t := by
    simpa only [neg_smul, one_smul] using
      (((hasDerivAt_id' t).const_sub t).smul_const v).const_add x
  have eq : (fun s => raw p σ f s v x) = raw p σ f t v ∘ y := by
    funext s
    simp only [Function.comp_apply, y, raw, add_assoc, ← add_smul]
    rw [show t - s + (1 - t) = 1 - s by ring, show t - s + -t = -s by ring]
  have d := ((h.cd_raw t v).differentiable (by simp) x).hasFDerivAt
  have hd := d.comp_hasDerivAt_of_eq t dy (by simp [y])
  have eq' (j) : raw (q j) σ f t v = fun z => v j * raw p σ f t v z := by
    funext z; rw [raw, hq, mul_assoc]; rfl
  rw [eq]
  rw [map_neg, fderiv_apply_eq_sum_pd] at hd
  simp only [eq', pd_const_mul]
  exact hd

theorem transport (ht : ∀ j, Test (q j)) (hq : ∀ j v, q j v = v j * p v) (x t) :
    HasDerivAt (fun s => R p σ f s x)
      (-(∑ j, pd j (R (q j) σ f t) x)) t := by
  have k j := h.change (ht j)
  have hi j := ((k j).inner t).int_pd j x
  simp_rw [fun j => (k j).pd_R t j x]
  rw [← integral_finsetSum _ (fun j _ => hi j), ← integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s v => -(∑ j, pd j (raw (q j) σ f s v) x)) univ_mem
    (Eventually.of_forall fun s => (h.inner s).meas x) (h.int_raw t x)
    ((integrable_finsetSum _ (fun j _ => hi j)).neg).aestronglyMeasurable ?_
    (integrable_finsetSum Finset.univ
      (fun (_ : Fin 3) _ => int_G.const_mul (2 ^ (1 : ℕ) * b * a)))
    (ae_of_all _ fun v s _ => h.transport_v hq v x s)).2
  exact ae_of_all _ fun v s _ => (norm_neg _).trans_le
    ((norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
      (norm_pd_le ..).trans ((fderiv_le_jnorm le_rfl).trans ((k j).jraw_G ..))))

theorem div (ht : ∀ j, Test (q j)) (hq : ∀ j v, q j v = v j * p v) (n : ℕ) (x) :
    ∑ j, pd j (A n (q j) σ f) x =
      n * A (n - 1) p σ f x + 0 ^ n * R p σ f 0 x - R p σ f 1 x := by
  have hd t : HasDerivAt (fun s => tick n s * R p σ f s x)
      (n * (tick (n - 1) t * R p σ f t x) -
        ∑ j, tick n t * pd j (R (q j) σ f t) x) t := by
    rw [sub_eq_add_neg, ← Finset.mul_sum, ← mul_neg, ← mul_assoc]
    exact (hasDerivAt_pow n t).mul (h.transport ht hq x t)
  have k j := h.change (ht j)
  have i := (h.int_tick (n - 1) x).const_mul (n : ℝ)
  have j := integrable_finsetSum Finset.univ (fun j _ => (k j).int_tick_pd n j x)
  have e := ftc hd (i.sub j)
  rw [integral_sub i j, integral_const_mul,
    integral_finsetSum _ (fun j _ => (k j).int_tick_pd n j x)] at e
  rw [show tick n 1 = 1 from one_pow _, one_mul] at e
  simp_rw [fun j => (k j).pd_A n j x]
  rw [A]
  unfold tick at *
  linarith only [e]

end Input

/-! ## Integration by parts

Removes a derivative at the cost of one time power: translate both
x and v so the argument of f stays fixed. The v derivative integrates out.
-/

theorem ibp0 (g : Scalar) (i : Fin 3) (hd : Differentiable ℝ g)
    (hg : Integrable g) (hi : Integrable (pd i g)) :
    ∫ v, pd i g v = 0 := by
  unfold pd at *
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => 1) (g := g) (v := Pi.single i 1)
    (by simp) (by simpa) (by simpa)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)

theorem dp (i) (y : V 3) : pd i (fun w => w) y = Pi.single i 1 := pd_id

theorem dx (g : Scalar) (dg : Differentiable ℝ g) (i x z) :
    pd i (fun y => g (y + z)) x = pd i g (x + z) := by
  rw [pd_fun_comp (f := fun y => y + z) (dg _) (by fun_prop),
    pd_add_const (f := fun y => y), dp]
  rfl

theorem dv (g : Scalar) (dg : Differentiable ℝ g) (i x v) (r : ℝ) :
    pd i (fun w => g (x + r • w)) v = r * pd i g (x + r • v) := by
  rw [pd_fun_comp (f := fun w => x + r • w) (dg _) (by fun_prop),
    pd_const_add, pd_fun_const_smul (f := fun y => y), dp, map_smul]
  rfl

namespace Input
variable (h : Input 1 p σ f b a) (hp : Differentiable ℝ p)
include h hp

theorem ibp_raw (i t v x) :
    pd i (fun w => raw p σ f t w x) v =
    raw (pd i p) σ f t v x + raw p (pd i σ) f t v x - t * pd i (raw p σ f t v) x := by
  have ds := h.s.contDiff.differentiable (by simp)
  have df := h.f.contDiff.differentiable (by simp)
  unfold raw
  rw [pd_fun_mul (hp _), pd_fun_mul, pd_const_mul, pd_fun_mul,
    dx σ ds, dx f df, dv σ ds, dv f df]
  · ring
  all_goals fun_prop

theorem pd_A_one (i) (ht : Test (pd i p)) {c} (hs : CBall 2 1 (pd i σ) c) :
    pd i (A 1 p σ f) = A 0 (pd i p) σ f + A 0 p (pd i σ) f := by
  funext x
  have k := h.change ht
  have l : Input 1 p (pd i σ) f c a := ⟨h.test, hs, h.f⟩
  rw [h.pd_A, Pi.add_apply, A, A, ← integral_add (k.int_tick _ x) (l.int_tick _ x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [tick, pow_one, pow_zero, one_mul]
  have I := k.int_raw t x
  have J := l.int_raw t x
  have L := ((h.inner t).int_pd i x).const_mul t

  -- Integral of total v derivative.
  have d : Differentiable ℝ (fun w => raw p σ f t w x) := by
    have ds := h.s.contDiff.differentiable (by simp)
    have df := h.f.contDiff.differentiable (by simp)
    unfold raw; fun_prop
  have e := funext (fun v => h.ibp_raw hp i t v x)
  have m := ibp0 _ i d (h.int_raw t x) (by rw [e]; exact (I.add J).sub L)
  rw [e, integral_sub, integral_add I J, integral_const_mul] at m
  · rw [h.pd_R]
    exact (sub_eq_zero.mp m).symm
  · exact I.add J
  · exact L

end Input

/-! ## Scalar double-divergence inverse -/

abbrev Slot₁ := Option (Fin 3)

def probe : Slot₁ → Scalar
  | none => fun _ => 1
  | some i => fun v => v i

def quad (i j : Fin 3) (v : V 3) := v i * v j

theorem test_probe (m) : Test (probe m) := by
  cases m
  · exact ⟨continuous_const, fun v => (norm_one (α := ℝ)).trans_le (one_le_pwt v)⟩
  · exact ⟨continuous_apply _, fun v => (norm_le_pi_norm v _).trans (norm_le_pwt v)⟩

theorem diff_quad (i j) : Differentiable ℝ (quad i j) :=
  (differentiable_apply i).mul (differentiable_apply j)

theorem test_quad (i j) : Test (quad i j) := by
  refine ⟨(diff_quad i j).continuous, fun v => ?_⟩
  rw [quad, norm_mul]
  calc
    _ ≤ ‖v‖ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (norm_le_pi_norm v _) (norm_le_pi_norm v _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := (norm_sq_le_rSq _).trans (le_add_of_nonneg_right zero_le_one)

theorem pd_quad (i j l v) :
    pd l (quad i j) v = (if i = l then v j else 0) + (if j = l then v i else 0) := by
  unfold quad
  rw [pd_fun_mul (differentiable_apply _ _) (differentiable_apply _ _), pd_proj, pd_proj]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]

theorem test_pd_quad (i j l) : Test (pd l (quad i j)) := by
  have c (P : Prop) [Decidable P] (m : Fin 3) :
      Continuous (fun v : V 3 => if P then v m else 0) := by
    by_cases h : P
    · simpa only [ite_eq_left h] using continuous_apply (A := fun _ => ℝ) m
    · simp only [ite_eq_right h]; exact continuous_const
  constructor
  · rw [funext (pd_quad i j l)]
    exact (c _ _).add (c _ _)
  intro v
  have h (P : Prop) [Decidable P] m : ‖if P then v m else 0‖ ≤ ‖v‖ := by
    split
    · exact norm_le_pi_norm v _
    · rw [norm_zero]; exact norm_nonneg _
  rw [pd_quad]
  refine (norm_add_le ..).trans ((add_le_add (h _ _) (h _ _)).trans ?_)
  rw [pwt]
  linarith only [sq_nonneg (‖v‖ - 1), norm_sq_le_rSq v]

def moment (m) (f : Scalar) := ∫ v, probe m v * f v

theorem probe_bound (h : CBall 1 k f a) (m v) : ‖probe m v * f v‖ ≤ a * G v := by
  rw [norm_mul, G, mul_left_comm]
  refine mul_le_mul ((test_probe m).bound _) ((peel (h.value _)).trans ?_)
    (norm_nonneg _) (pwt_nonneg _)
  exact mul_le_mul_of_nonneg_left (wt_mono (by norm_num) _) h.nonneg

theorem int_probe (h : CBall 1 k f a) (m) : Integrable (fun v => probe m v * f v) :=
  (int_G.const_mul a).mono'
    ((test_probe m).cont.mul h.smooth.continuous).aestronglyMeasurable
    (ae_of_all _ (probe_bound h m))

theorem moment_bound {r} (h : TBall embR 1 r f a) (m) :
    |moment m f| ≤ fee * a := by
  rw [mul_comm, fee, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (int_G.const_mul a)
    (ae_of_all _ (probe_bound (cBall₀_of_tBall h) m))

theorem moment_sub (h : TBound embR 1 f) {g} (h' : TBound embR 1 g) (m) :
    moment m (f - g) = moment m f - moment m g := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h'⟩ := h'
  unfold moment
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (int_probe (cBall₀_of_tBall h) m) (int_probe (cBall₀_of_tBall h') m)

/-! ### Normalized Gaussian and defect profiles -/

def mass := ∫ v, wt (-8) v
def rho (x) := mass⁻¹ * wt (-8) x

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_wt _) (int_wt (by norm_num))
    (wt_nonneg _) (wt_pos _ 0).ne'

theorem rho_integral : ∫ x, rho x = 1 := by
  unfold rho
  rw [integral_const_mul]
  exact inv_mul_cancel₀ mass_pos.ne'

def defect : Slot₁ → Scalar
  | none => (4 : ℝ) • rho + ∑ i, fun x => x i * pd i rho x
  | some i => -pd i rho

theorem pd_rho (i x) : pd i rho x = -16 * (x i * rho x) := by
  have dr : pd i rSq x = 2 * x i := by
    have h (j) : DifferentiableAt ℝ (fun y : V 3 => y j * y j) x := by fun_prop
    unfold rSq
    simp only [pow_two]
    rw [pd_fun_sum (fun j _ => h j)]
    simp_rw [pd_fun_mul (differentiable_apply _ _) (differentiable_apply _ _), pd_proj]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, two_mul]
  let s (y) := -8 * rSq y
  have ds : pd i s x = -8 * (2 * x i) := by
    unfold s; rw [pd_const_mul, dr]
  unfold rho
  rw [pd_const_mul]
  have d : pd i (wt (-8)) x = wt (-8) x * pd i s x := by
    have hd : DifferentiableAt ℝ s x := by unfold s rSq; fun_prop
    change fderiv ℝ (fun y => Real.exp (s y)) x _ = _
    rw [fderiv_exp hd]
    rfl
  rw [d, ds]
  ring

theorem rho8 : ∃ b, TBall embR 8 1 rho b := by
  obtain ⟨_, h⟩ := tBall_wt (-8) zero_lt_one
  rw [neg_neg] at h
  exact ⟨_, h.smul mass⁻¹⟩

theorem times_coord {q} (hf : ∃ b, TBall embR q 1 f b) (i) :
    ∃ b, TBall embR (-2 + q) 1 (fun x => x i * f x) b := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, h⟩ := tBall_coord (q := -2) (by norm_num) zero_lt_one i
  exact ⟨_, h.bilinear hf (· * ·) (ContinuousLinearMap.mul ℂ ℂ)
    (fun x y => (Complex.ofReal_mul x y).symm)⟩

theorem drho6 (i) : ∃ b, TBall embR 6 1 (pd i rho) b := by
  obtain ⟨_, h⟩ := times_coord rho8 i
  norm_num at h
  rw [funext (pd_rho i)]
  exact ⟨_, h.smul (-16)⟩

theorem defect_ball (m) : ∃ b, TBall embR 4 1 (defect m) b := by
  cases m with
  | none =>
    obtain ⟨_, h⟩ := rho8
    choose a ha using fun i => times_coord (drho6 i) i
    norm_num at ha
    exact ⟨_, ((h.lower (by norm_num : (4 : ℝ) ≤ 8)).smul 4).add
      (TBall.sum zero_lt_one _ (fun i _ => ha i))⟩
  | some i =>
    obtain ⟨_, h⟩ := drho6 i
    exact ⟨_, (h.lower (by norm_num)).neg⟩

def seed : Slot₁ → Scalar
  | none => rho
  | some i => pd i rho

theorem seed6 (m) : ∃ b, TBall embR 6 1 (seed m) b := by
  cases m with
  | none =>
    obtain ⟨_, h⟩ := rho8
    exact ⟨_, h.lower (by norm_num)⟩
  | some i => exact drho6 i

theorem seed_tBall : ∃ b, ∀ m, TBall embR 2 1 (seed m) b := by
  choose a ha using seed6
  obtain ⟨b, hb⟩ := Finite.exists_le a
  exact ⟨b, fun m => ((ha m).mono (hb m)).lower (by norm_num)⟩

theorem seed_tBound (m) : TBound embR 2 (seed m) :=
  let ⟨_, h⟩ := seed_tBall; (h m).toTBound

theorem seed_cBall (k) : ∃ b, ∀ m, CBall 2 k (seed m) b := by
  have h m : TBound embR 6 (seed m) := ⟨1, seed6 m⟩
  choose a ha using fun m => (h m).cBall (by norm_num : (2 : ℝ) < 6) k
  obtain ⟨b, hb⟩ := Finite.exists_le a
  exact ⟨b, fun m => (ha m).mono (hb m)⟩

/-! ### Scalar operator and gradient -/

def pot (f : Scalar) (i j) := A 1 (quad i j) rho f

def grad (f : Scalar) (i j l) :=
  A 0 (pd l (quad i j)) rho f + A 0 (quad i j) (pd l rho) f

theorem quad_swap (i j) : quad i j = quad j i := funext fun _ => mul_comm ..

theorem pot_swap (f i j) : pot f i j = pot f j i := by
  unfold pot; rw [quad_swap]

theorem grad_swap (f i j l) : grad f i j l = grad f j i l := by
  unfold grad; rw [quad_swap]

theorem pot_sub (hf : TBound embR 1 f) {g} (hg : TBound embR 1 g) (i j) :
    pot (f - g) i j = pot f i j - pot g i j :=
  A_sub (test_quad ..) (seed_tBound none) hf hg 1

theorem grad_sub (hf : TBound embR 1 f) {g} (hg : TBound embR 1 g) (i j l) :
    grad (f - g) i j l = grad f i j l - grad g i j l := by
  have hs : TBound embR 2 rho := seed_tBound none
  have ht : TBound embR 2 (pd l rho) := seed_tBound (some l)
  unfold grad
  rw [A_sub (test_pd_quad ..) hs hf hg, A_sub (test_quad ..) ht hf hg]
  exact sub_add_sub_comm ..

theorem combine {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    c * a ≤ (2 * c) * a ∧ c * a + c * a = (2 * c) * a := by
  rw [mul_assoc, two_mul]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hc ha), rfl⟩

theorem tube_estimate :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {r f a}, r ≤ 1 → TBall embR 1 r f a →
      ∀ i j, TBall embR 1 r (pot f i j) (c * a) ∧
             ∀ l, TBall embR 1 r (grad f i j l) (c * a) := by
  obtain ⟨b, hb⟩ := seed_tBall
  let c := 34 * fee * b
  have nn : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) fee_nonneg) (hb none).nonneg
  refine ⟨2 * c, mul_nonneg zero_le_two nn, fun {r f a} hr hf i j => ?_⟩
  have h {p} (hp : Test p) (m n) : TBall embR 1 r (A n p (seed m) f) (c * a) := by
    simpa only [c, mul_assoc] using A_tBall hp ((hb m).shrink hf.pos hr) hf n
  obtain ⟨hc, he⟩ := combine nn hf.nonneg
  refine ⟨(h (test_quad i j) none 1).mono hc, fun l => ?_⟩
  rw [← he]
  exact (h (test_pd_quad i j l) none 0).add (h (test_quad i j) (some l) 0)

theorem real_estimate (k) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {f a}, TBound embR 1 f → CBall 1 k f a →
      ∀ i j, CBall 1 k (pot f i j) (c * a) ∧
             ∀ l, CBall 1 k (grad f i j l) (c * a) := by
  obtain ⟨b, hb⟩ := seed_cBall k
  let c := 34 * fee * (2 ^ k * b)
  have nn : 0 ≤ c :=
    mul_nonneg (mul_nonneg (by norm_num) fee_nonneg)
      (mul_nonneg (pow_nonneg zero_le_two _) (hb none).nonneg)
  refine ⟨2 * c, mul_nonneg zero_le_two nn, fun {f a} hr hf i j => ?_⟩
  have h {p} (hp : Test p) (m n) : CBall 1 k (A n p (seed m) f) (c * a) := by
    simpa only [c, mul_assoc] using Input.cBall ⟨hp, hb m, hf⟩ (seed_tBound m) hr n
  obtain ⟨hc, he⟩ := combine nn hf.nonneg
  refine ⟨(h (test_quad i j) none 1).mono hc, fun l => ?_⟩
  rw [← he]
  exact (h (test_pd_quad i j l) none 0).add (h (test_quad i j) (some l) 0)

theorem pot_smooth (hf : TBound embR 1 f) (i j) : ContDiff ℝ ∞ (pot f i j) :=
  (A_tBound (test_quad i j) (seed_tBound none) hf 1).smooth

theorem grad_smooth (hf : TBound embR 1 f) (i j l) : ContDiff ℝ ∞ (grad f i j l) :=
  (A_tBound (test_pd_quad i j l) (seed_tBound none) hf 0).smooth.add
    (A_tBound (test_quad i j) (seed_tBound (some l)) hf 0).smooth

theorem pd_pot (hf : CBall 1 1 f a) (i j l) :
    pd l (pot f i j) = grad f i j l :=
  let ⟨_, hb⟩ := seed_cBall 1
  Input.pd_A_one ⟨test_quad i j, hb none, hf⟩ (diff_quad i j)
    l (test_pd_quad ..) (hb (some l))

/-! ### Computing the defect -/

theorem base_start (f x) : R (probe none) rho f 0 x = f x := by
  simp only [R, raw, probe, neg_zero, zero_smul, add_zero, sub_zero, one_smul, one_mul]
  rw [integral_mul_const, integral_add_left_eq_self, rho_integral, one_mul]

theorem end_eq (p f x) :
    R p rho f 1 x = rho x * ∫ v, p (x - v) * f v := by
  unfold R
  rw [← integral_sub_left_eq_self (fun v => raw p rho f 1 v x) volume x,
    ← integral_const_mul]
  simp_rw [raw, sub_self, zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]
  simp_rw [mul_left_comm (rho x)]

theorem base_end (f x) : R (probe none) rho f 1 x = rho x * moment none f := by
  rw [end_eq]; rfl

theorem first_end (hf : CBall 1 1 f a) (i x) :
    R (probe (some i)) rho f 1 x =
    rho x * (x i * moment none f - moment (some i) f) := by
  rw [end_eq, moment, moment, ← integral_const_mul (x i), ← integral_sub
    ((int_probe hf none).const_mul (x i)) (int_probe hf (some i))]
  simp only [probe, Pi.sub_apply, sub_mul, one_mul]

theorem first_pd (hf : CBall 1 1 f a) (i x) :
    pd i (R (probe (some i)) rho f 1) x =
      (rho x + x i * pd i rho x) * moment none f -
        pd i rho x * moment (some i) f := by
  have dr : Differentiable ℝ rho := (seed_tBound none).smooth.differentiable (by simp)
  rw [funext (first_end hf i), pd_fun_mul (dr _), pd_sub_const, pd_fun_mul,
    pd_proj, pd_const, ite_eq_left rfl]
  · ring
  all_goals fun_prop

theorem exists_input (hf : CBall 1 1 f a) (m) :
    ∃ b, Input 1 (probe m) rho f b a :=
  let ⟨_, hb⟩ := seed_cBall 1; ⟨_, test_probe m, hb none, hf⟩

theorem div_zero (hf : CBall 1 1 f a) (x) :
    ∑ i, pd i (A 0 (probe (some i)) rho f) x = f x - rho x * moment none f := by
  obtain ⟨_, h⟩ := exists_input hf none
  have e := h.div (fun i => test_probe (some i)) (fun i v => (mul_one (v i)).symm) 0 x
  simpa only [base_start, base_end, Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add] using e

theorem div_row (ht : TBound embR 1 f) (hf : CBall 1 1 f a) (i x) :
    ∑ j, pd i (pd j (pot f i j)) x =
    pd i (A 0 (probe (some i)) rho f) x - pd i (R (probe (some i)) rho f 1) x := by
  obtain ⟨_, h⟩ := exists_input hf (some i)
  have e : (fun y => ∑ j, pd j (pot f i j) y) =
      (fun y => A 0 (probe (some i)) rho f y - R (probe (some i)) rho f 1 y) := by
    funext y
    simpa only [pot, Nat.cast_one, one_mul, pow_one, zero_mul, add_zero, Nat.sub_self]
      using h.div (test_quad i) (fun j v => mul_comm (v i) (v j)) 1 y
  have d j : DifferentiableAt ℝ (pd j (pot f i j)) x := by
    rw [pd_pot hf]
    exact (grad_smooth ht ..).differentiable (by simp) _
  rw [← pd_fun_sum (fun j _ => d j), e]
  exact pd_fun_sub ((h.outer 0).regular.differentiable (by simp) _)
    ((h.cd_R 1).differentiable (by simp) _)

/-- Double divergence recovers the input modulo fixed Gaussian moment defect. -/
theorem double_div (ht : TBound embR 1 f) (hf : CBall 1 1 f a) (x) :
    ∑ i, ∑ j, pd i (pd j (pot f i j)) x =
    f x - ∑ m, defect m x * moment m f := by
  simp only [div_row ht hf, Finset.sum_sub_distrib, div_zero hf, first_pd hf]
  rw [Fintype.sum_option]
  simp only [defect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  ring

end Bog
end

open MeasureTheory Set
open Constraint
open scoped Topology Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace Bog
open scoped EffTactic

/-! ## Vector and tensor assembly -/

abbrev Value := ℝ × V 3

def read : Slot₁ → Value →L[ℝ] ℝ
  | none => .fst ..
  | some i => (ContinuousLinearMap.proj i).comp (.snd ..)

def inject (i : Slot₁) (v : ℝ) : Value :=
  (if none = i then v else 0, fun j => if some j = i then v else 0)

theorem read_inject (i j v) : read i (inject j v) = if i = j then v else 0 := by
  cases i <;> rfl

theorem value_ext {u v : Value} (h : ∀ i, read i u = read i v) : u = v :=
  Prod.ext (h none) (funext fun i => h (some i))

def src (f : Source) (i : Slot₁) (x : V 3) := read i (f x)

def b (s : Slot) : Source := fun x => inject s.1 (defect s.2 x)
def ell (s : Slot) (f : Source) := moment s.2 (src f s.1)

def spinTerm (f : Source) (i j k : Fin 3) :=
  grad (src f (some i)) j k k + grad (src f (some j)) i k k -
    grad (src f (some k)) i j k
def spin (f : Source) (i j : Fin 3) := ∑ k, spinTerm f i j k

def Q (f : Source) (x : V 3) : Change.Jet :=
  ((Matrix.of fun i j => pot (src f none) i j x,
    Matrix.of fun i j => spin f i j x),
    fun k => Matrix.of fun i j => grad (src f none) i j k x)

variable {f g : Source} {r a : ℝ} {k : ℕ}

theorem src_sub (i) : src (f - g) i = src f i - src g i :=
  funext fun _ => map_sub _ _ _

theorem tc (h : TBall embSrc 1 r f a) : ∀ i, TBall embR 1 r (src f i) a
  | none => h.fst
  | some i => h.snd.apply i

theorem cc (h : CBall 1 k f a) : ∀ i, CBall 1 k (src f i) a
  | none => h.fst
  | some i => h.snd.apply i

theorem bc (h : TBound embSrc 1 f) (i) : TBound embR 1 (src f i) :=
  let ⟨_, _, h⟩ := h; (tc h i).toTBound

theorem ell_bound (s : Slot) (h : TBall embSrc 1 r f a) : |ell s f| ≤ fee * a :=
  moment_bound (tc h _) _

theorem ell_sub (s) (h : TBound embSrc 1 f) (h' : TBound embSrc 1 g) :
    ell s (f - g) = ell s f - ell s g := by
  unfold ell
  rw [src_sub]
  exact moment_sub (bc h _) (bc h' _) _

theorem b_ball (s : Slot) : ∃ a, TBall embSrc 4 1 (b s) a := by
  obtain ⟨a, h⟩ := defect_ball s.2
  have h0 : TBall embR 4 1 0 a := (TBall.zero h.pos).mono h.nonneg
  have p (i) : TBall embR 4 1 (fun x => if i = s.1 then defect s.2 x else 0) a := by
    by_cases e : i = s.1
    · simpa only [ite_eq_left e]
    · simp only [ite_eq_right e]
      exact h0
  exact ⟨a, (p none).prod (TBall.pi fun j => p (some j))⟩

theorem read_sum (i f x) :
    read i ((∑ s, ell s f • b s) x) = ∑ m, defect m x * moment m (src f i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Fintype.sum_prod_type,
    b, read_inject, smul_eq_mul, mul_ite, mul_zero, ell]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem spin_sub (h : TBound embSrc 1 f) (h' : TBound embSrc 1 g) (i j) :
    spin (f - g) i j = spin f i j - spin g i j := by
  rw [spin, spin, spin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [spinTerm, src_sub, grad_sub (bc h _) (bc h' _)]
  abel

theorem Q_sub (h : TBound embSrc 1 f) (h' : TBound embSrc 1 g) :
    Q (f - g) = Q f - Q g := by
  funext x
  simp only [Pi.sub_apply, Q, src_sub, spin_sub h h',
    pot_sub (bc h _) (bc h' _), grad_sub (bc h _) (bc h' _)]
  rfl

theorem spin_swap (f i j) : spin f i j = spin f j i :=
  Finset.sum_congr rfl fun k _ => by
    unfold spinTerm
    rw [add_comm, grad_swap _ i j]

theorem Q_symm (f) : IsSymm (fun x => (Q f x).1) := by
  intro x
  constructor
  · exact Matrix.ext fun i j => congrFun (pot_swap (src f none) j i) x
  · exact Matrix.ext fun i j => congrFun (spin_swap f j i) x

/-! ### Jet and differential identity -/

def outPair (f : Source) : Pair := fun x => (Q f x).1

section

variable (h : TBound embSrc 1 f) (c : CBall 1 1 f a)
include h

theorem dG (s i j k x) : DifferentiableAt ℝ (grad (src f s) i j k) x :=
  (grad_smooth (bc h s) i j k).differentiable (by simp) x

theorem dSpinTerm (i j k x) : DifferentiableAt ℝ (spinTerm f i j k) x :=
  ((dG h ..).add (dG h ..)).sub (dG h ..)

theorem pd_fst (k x) :
    pd k (fst (outPair f)) x = Matrix.of fun i j => pd k (pot (src f none) i j) x :=
  pd_matrixOf fun i j => (pot_smooth (bc h none) i j).differentiable (by simp) x

theorem pd_snd (k x) :
    pd k (snd (outPair f)) x = Matrix.of fun i j => pd k (spin f i j) x :=
  pd_matrixOf (a := spin f) fun _ _ => .sum fun _ _ => dSpinTerm h ..

include c

theorem Q_jet : Change.jet (outPair f) = Q f := by
  funext x
  refine Prod.ext rfl (funext fun k => ?_)
  change pd k (fst (outPair f)) x = Matrix.of fun i j => grad (src f none) i j k x
  simp only [pd_fst h, pd_pot (cc c none)]

theorem dd_fst (i j x) :
    pd i (pd j (fst (outPair f))) x i j = pd i (pd j (pot (src f none) i j)) x := by
  have d u v : DifferentiableAt ℝ (pd j (pot (src f none) u v)) x := by
    rw [pd_pot (cc c none)]; exact dG h ..
  rw [funext (pd_fst h j), pd_matrixOf d, Matrix.of_apply]

theorem dSpin_sum (i x) : ∑ j, pd j (spin f i j) x =
    ∑ j, ∑ k, pd j (pd k (pot (src f (some i)) j k)) x := by
  let X j k := pd j (grad (src f (some j)) i k k) x
  have swap j k : pd j (grad (src f (some k)) i j k) x = X k j := by
    unfold X
    rw [← pd_pot (cc c _), ← pd_pot (cc c _)]
    exact pd_comm ((pot_smooth (bc h _) i j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) _ _
  have e j k : pd j (spinTerm f i j k) x =
      pd j (grad (src f (some i)) j k k) x + X j k - X k j := by
    rw [spinTerm, pd_sub ((dG h ..).add (dG h ..)) (dG h ..),
      pd_add (dG h ..) (dG h ..), swap]
  simp only [spin, pd_sum (fun k _ => dSpinTerm h i _ k x), e, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, pd_pot (cc c _)]
  rw [show ∑ j, ∑ k, X j k = ∑ k, ∑ j, X j k from Finset.sum_comm, add_sub_cancel_right]

theorem L_read (x) : ∀ s, read s (L (outPair f) x) =
    ∑ j, ∑ k, pd j (pd k (pot (src f s) j k)) x
  | none => by
      change ∑ i, ∑ j, pd i (pd j (fst (outPair f))) x i j = _
      simp only [dd_fst h c]
  | some i => by
      change ∑ j, pd j (snd (outPair f)) x i j = _
      simp only [pd_snd h, Matrix.of_apply]
      exact dSpin_sum h c i x

theorem Q_inverse : L (outPair f) = f - ∑ s, ell s f • b s := by
  funext x
  refine value_ext fun i => ?_
  rw [Pi.sub_apply, map_sub, L_read h c, read_sum]
  exact double_div (bc h _) (cc c _) _

end

/-! ### Bounds -/

theorem factors (w a : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) :
    w * a ≤ (9 * w) * a ∧ (∑ _ : Fin 3, (w * a + w * a + w * a)) = (9 * w) * a :=
  ⟨mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hw (by norm_num)) ha, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring⟩

theorem QT : ∃ w, ∀ {r f a}, r ≤ 1 → TBall embSrc 1 r f a →
    TBall embJet 1 r (Q f) (w * a) := by
  obtain ⟨v, nv, hv⟩ := tube_estimate
  refine ⟨9 * v, fun {r f a} hr h => ?_⟩
  obtain ⟨le, eq⟩ := factors v a nv h.nonneg
  have p i j := (hv hr (tc h none) i j).1
  have g s i j := (hv hr (tc h s) i j).2
  have u i j : TBall embR 1 r (spin f i j) (9 * v * a) := by
    rw [← eq, spin]
    exact TBall.sum h.pos _ fun _ _ => ((g ..).add (g ..)).sub (g ..)
  exact TBall.prod (TBall.prod (TBall.mat fun i j => (p i j).mono le) (TBall.mat u))
    (TBall.pi fun l => TBall.mat fun i j => (g none i j l).mono le)

theorem QC (k) : ∃ w, ∀ {f a}, TBound embSrc 1 f → CBall 1 k f a →
    CBall 1 k (Q f) (w * a) := by
  obtain ⟨v, nv, hv⟩ := real_estimate k
  refine ⟨9 * v, fun {f a} hr h => ?_⟩
  obtain ⟨le, eq⟩ := factors v a nv h.nonneg
  have p i j := (hv (bc hr _) (cc h none) i j).1
  have g s i j := (hv (bc hr _) (cc h s) i j).2
  have u i j : CBall 1 k (spin f i j) (9 * v * a) := by
    rw [← eq, spin]
    exact CBall.sum _ fun _ _ => ((g ..).add (g ..)).sub (g ..)
  exact CBall.prod (CBall.prod (CBall.mat fun i j => (p i j).mono le) (CBall.mat u))
    (CBall.pi fun l => CBall.mat fun i j => (g none i j l).mono le)

/-! ## Effectiveness of integration

Over cubes, iterate interval integration. Then for the whole space
use the Gaussian tail bound and `Eff.approx`.
-/

def cube (n : ℕ) (w : ℝ) : Set (V n) :=
  univ.pi fun _ => Icc (-w) w

theorem cube_compact (n w) : IsCompact (cube n w) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem cube_vol (n w) :
    volume.restrict (cube n w) =
      Measure.pi (fun _ : Fin n => volume.restrict (Icc (-w) w)) := by
  rw [volume_pi, cube, Measure.restrict_pi_pi]

def cubeInt {n : ℕ} (w) (g : V n → ℝ) := ∫ v in cube n w, g v

theorem cubeInt₀ (w) (g : V 0 → ℝ) : cubeInt w g = g 0 := by
  conv_lhs => rw [show g = fun _ => g 0 from funext fun _ => congrArg g (Subsingleton.elim ..)]
  rw [cubeInt, cube_vol, integral_const, measureReal_def, Measure.pi_empty_univ,
    ENNReal.toReal_one, one_smul]

def cons {n} (x : ℝ) (v : V n) : V (n + 1) := Fin.cons x v

@[local effective] theorem eff_cons {n} : Eff (@cons n) := Eff.finCons

theorem cons_cont {n} (x) : Continuous (@cons n x) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa [cons] using (continuous_const : Continuous (fun _ : V n => x))
  | succ i => simpa [cons] using continuous_apply (A := fun _ => ℝ) i

theorem cubeInt_succ {n w} (hw : 0 ≤ w) (g : V (n + 1) → ℝ) (hc : Continuous g) :
    cubeInt w g = ∫ t in -w..w, cubeInt w (fun v => g (cons t v)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  let μ := volume.restrict (Icc (-w) w)
  have hm : MeasurePreserving e (μ.prod (volume.restrict (cube n w)))
      (volume.restrict (cube (n + 1) w)) := by
    rw [cube_vol, cube_vol]
    exact (measurePreserving_piFinSuccAbove (fun _ => μ) 0).symm
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (cube_compact (n + 1) w)
  have ee t v : e (t, v) = cons t v := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, cons]
  rw [cubeInt, ← hm.integral_comp' g, integral_prod (fun x => g (e x))
      ((hm.integrable_comp_emb e.measurableEmbedding).mpr hi),
    intervalIntegral.integral_of_le (neg_nonpos.mpr hw |>.trans hw),
    ← integral_Icc_eq_integral_Ioc]
  simp only [ee]
  rfl

variable {X : Type} [Rep X]

theorem eff_cube {n} (w : X → ℝ) (g : X → V n → ℝ)
    (ew : Eff w) (hw : ∀ x, 0 ≤ w x) (eg : Eff g) (hc : ∀ x, Continuous (g x)) :
    Eff (fun x => cubeInt (w x) (g x)) := by
  induction n generalizing X with
  | zero =>
    simp_rw [cubeInt₀]
    effective
  | succ n ih =>
    simp_rw [fun x => cubeInt_succ (hw x) (g x) (hc x)]
    apply Eff.intervalIntegral Eff.real_add Eff.real_mul (by effective) ew
    apply Eff.curry
    exact ih (fun t : X × ℝ => w t.1) (fun t v => g t.1 (cons t.2 v))
      (by effective) (fun _ => hw _) (by effective)
      (fun t => (hc t.1).comp (cons_cont t.2))

theorem cube_error (g : V 3 → ℝ) (hc : Continuous g)
    {d : ℝ} (hb : ∀ v, ‖g v‖ ≤ d * G v) {w} (hw : 0 < w) :
    w * dist (∫ v, g v) (cubeInt w g) ≤ ∫ v, |d| * (pwt v * G v) := by
  have hi : Integrable g :=
    (int_G.const_mul d).mono' hc.aestronglyMeasurable (ae_of_all _ hb)
  have m := (cube_compact 3 w).measurableSet
  have j := int_pwt_G.const_mul |d|
  rw [← integral_add_compl m hi, cubeInt, dist_eq_norm, add_sub_cancel_left]
  nth_rw 1 [← Real.norm_of_nonneg hw.le]
  rw [← norm_mul, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le (j.integrableOn (s := (cube 3 w)ᶜ)) ?_).trans
    (setIntegral_le_integral j (ae_of_all _ fun v =>
      mul_nonneg (abs_nonneg d) (mul_nonneg (pwt_nonneg v) (G_nonneg v))))
  filter_upwards [ae_restrict_mem m.compl] with v hv
  have hv' : w ≤ ‖v‖ := le_of_not_gt fun h =>
    hv (fun i _ => abs_le.mp ((norm_le_pi_norm v i).trans h.le))
  rw [norm_mul, Real.norm_of_nonneg hw.le, mul_left_comm |d|]
  exact mul_le_mul (hv'.trans (norm_le_pwt v)) ((hb v).trans
    (mul_le_mul_of_nonneg_right (le_abs_self d) (G_nonneg v)))
    (norm_nonneg _) (pwt_nonneg v)

theorem eff_integral (g : X → V 3 → ℝ)
    (eg : Eff g) (hc : ∀ x, Continuous (g x))
    {d : ℝ} (hb : ∀ x v, ‖g x v‖ ≤ d * G v) :
    Eff (fun x => ∫ v, g x v) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ v, |d| * (pwt v * G v))
  refine Eff.approx (fun x (n : ℕ) => cubeInt (n + 1) (g x))
    (fun _ n => N / (n + 1)) ?_ ?_ ?_ ?_
  · apply Eff.curry
    exact eff_cube (fun t : X × ℕ => t.2 + 1) (fun t => g t.1)
      (by effective) (by intro; positivity) (by effective) (fun _ => hc _)
  · effective
    intro; positivity
  · exact fun x n => (le_div_iff₀' (by positivity)).mpr
      ((cube_error (g x) (hc x) (hb x) (by positivity)).trans hN.le)
  · intro x r hr
    obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) / r)
    refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    exact (div_lt_iff₀' hr).mp (hn.trans (lt_add_one _))

/-! ### Effective kernels -/

@[local effective] theorem eff_gaussian : Eff wt := by
  unfold wt rSq
  effective

@[local effective] theorem eff_mass : Eff mass := by
  have e : Eff (fun _ : ℕ => ∫ v, wt (-8) v) := by
    refine eff_integral _ (by effective) (fun _ => continuous_wt _) (d := 1) (fun _ v => ?_)
    rw [Real.norm_of_nonneg (wt_nonneg _ _), one_mul]
    exact (wt_mono (show (-8 : ℝ) ≤ -1 / 16 by norm_num) v).trans
      (le_mul_of_one_le_left (wt_nonneg _ _) (one_le_pwt _))
  exact e.app (show Eff 0 by effective)

@[local effective] theorem eff_rho : Eff rho := by
  unfold rho; effective
  exact fun _ => mass_pos.ne'

theorem eff_pd_rho : Eff (fun i => pd i rho) := by
  simp_rw [fun i => funext (pd_rho i)]
  effective

theorem eff_defect (m) : Eff (defect m) := by
  have h := eff_pd_rho
  cases m <;> rw [defect] <;> effective

theorem eff_inject (i) : Eff (inject i) := by
  unfold inject
  cases i <;> simp <;> effective

theorem eff_b (s : Slot) : Eff (b s) :=
  (eff_inject _).comp (eff_defect _)

@[local effective] theorem eff_probe (m) : Eff (probe m) := by
  cases m <;> rw [probe] <;> effective

@[local effective] theorem eff_quad : Eff quad := by unfold quad; effective

theorem eff_pd_quad : Eff (fun i j l => pd l (quad i j)) := by
  simp_rw [fun i j l => funext (pd_quad i j l)]
  effective

theorem eff_src (m) : Eff (fun f => src f m) := by
  cases m with
  | none => exact show Eff (fun (f : Source) x => (f x).1) by effective
  | some i => exact show Eff (fun (f : Source) x => (f x).2 i) by effective

abbrev Arg (r a : ℝ) := { f // TBall embSrc 1 r f a }

theorem arg_src (m) : Eff (fun f : Arg r a => src f.val m) :=
  (eff_src m).comp Eff.subtype_val

theorem eff_ell (s : Slot) (r a) : Eff (fun f : Arg r a => ell s f.val) := by
  have e := arg_src (r := r) (a := a) s.1
  exact eff_integral (fun f : Arg r a => fun v => probe s.2 v * src f.val s.1 v)
    (by effective)
    (fun f => (test_probe _).cont.mul (tc f.property s.1).smooth.continuous)
    (fun f => probe_bound (cBall₀_of_tBall (tc f.property s.1)) s.2)

theorem eff_seed (m) : Eff (seed m) := by
  cases m with
  | none => exact eff_rho
  | some i => exact eff_pd_rho.app (show Eff i by effective)

theorem eff_R (p) (ep : Eff p) (hp : Test p) (m s) :
    Eff (fun f : Arg r a => R p (seed m) (src f.val s)) := by
  obtain ⟨M, hm⟩ := seed_cBall 0
  have h (f : Arg r a) : Input 0 p (seed m) (src f.val s) M a :=
    ⟨hp, hm m, cBall₀_of_tBall (tc f.property s)⟩
  have e := arg_src (r := r) (a := a) s
  have em := eff_seed m
  unfold R
  apply Eff.curry
  apply Eff.curry
  apply eff_integral
  · unfold raw; effective
  · exact fun _ => (h _).cont_raw _ _
  · exact fun _ v => (h _).raw_G _ v _

theorem eff_A (p) (ep : Eff p) (hp : Test p) (m s n) :
    Eff (fun f : Arg r a => A n p (seed m) (src f.val s)) := by
  have e := eff_R (r := r) (a := a) p ep hp m s
  unfold A dt tick
  simp_rw [← intervalIntegral.integral_of_le zero_le_one]
  apply Eff.curry
  exact Eff.intervalIntegral Eff.real_add Eff.real_mul (by effective) (by effective)
    (by effective)

theorem eff_pot (s) : Eff (fun f : Arg r a => pot (src f.val s)) :=
  Eff.of_pointwise fun i => Eff.of_pointwise fun j =>
    eff_A _ (by effective) (test_quad i j) none s 1

theorem eff_grad (s) : Eff (fun f : Arg r a => grad (src f.val s)) := by
  refine Eff.of_pointwise fun i => Eff.of_pointwise fun j => Eff.of_pointwise fun l => ?_
  have ep : Eff (pd l (quad i j)) :=
    ((eff_pd_quad.app (show Eff i by effective)).app (show Eff j by effective)).app
      (show Eff l by effective)
  have e := eff_A (r := r) (a := a) _ ep (test_pd_quad ..) none s 0
  have d := eff_A (r := r) (a := a) _ (by effective) (test_quad i j) (some l) s 0
  simp only [seed] at e d
  unfold grad; effective

theorem eff_Q (r a) : Eff (fun f : Arg r a => Q f.val) := by
  have e := eff_pot (r := r) (a := a) none
  have d := eff_grad (r := r) (a := a) none
  have g : Eff (fun f : Arg r a => fun i => grad (src f.val (some i))) :=
    Eff.of_pointwise fun i => eff_grad _
  unfold Q spin spinTerm; effective

/-! ## Closing the contract -/

theorem exists_kernel : Nonempty Kernel := by
  choose w hw using b_ball
  obtain ⟨v, hv⟩ := Finite.exists_le w
  obtain ⟨t, ht⟩ := QT
  choose u hu using QC
  let c := max (max v 1) (max t fee)
  have hL : max v 1 ≤ c := le_max_left ..
  have hR : max t fee ≤ c := le_max_right ..
  obtain ⟨vc, one⟩ := max_le_iff.mp hL
  obtain ⟨tc, fc⟩ := max_le_iff.mp hR
  exact ⟨{
    Q, b, c
    ℓ := ell
    cj := fun j => max (u j) 1
    cpos := zero_lt_one.trans_le one
    cjpos := fun _ => zero_lt_one.trans_le (le_max_right ..)
    b_tBall := fun i => (hw i).mono ((hv i).trans vc)
    Q_tBall := fun r h => (ht r h).mono (mul_le_mul_of_nonneg_right tc h.nonneg)
    Q_cBall := fun h g =>
      (hu _ h g).mono (mul_le_mul_of_nonneg_right (le_max_left ..) g.nonneg)
    ℓ_bound := fun i _ _ _ h =>
      (ell_bound i h).trans (mul_le_mul_of_nonneg_right fc h.nonneg)
    Q_sub, Q_symm, Q_jet, Q_inverse
    ℓ_sub := fun i => ell_sub i
    b_eff := eff_b
    Q_eff := eff_Q
    ℓ_eff := eff_ell
  }⟩

end Bog

public theorem makeKernelAPI : KernelAPI := ⟨Bog.exists_kernel⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.makeKernelAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
