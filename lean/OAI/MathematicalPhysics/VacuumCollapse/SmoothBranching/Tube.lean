module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube.RenderTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PhysicalMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Advancing kernels

The basic tube integrates a weighted velocity average (`push`) over a short
time interval. We show the divergence identity (fundamental theorem along
lines), and support, regularity and operator estimates.

On the torus we compute the symbol: a time integral of a Schwartz function
at `tξ`. Absolute values *inside* this integral suffice to get order −1.
The endpoint averaging has a smoothing symbol. All estimates use real-weight
Sobolev norms on continuous periodic functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open Micro Set MeasureTheory
open scoped ContDiff FastInstances

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Kernel
variable (a : Kernel n) {f : V n → E}

/-- Time integral of the advancing average speeds. Linear extension for rough fields. -/
def tube (ε : ℝ) : (V n → E) →ₗ[ℝ] (V n → E) where
  toFun g x := hamInt (volume.restrict (Icc 0 ε)) (fun t => a.push t g x)
  map_add' g h := by
    funext
    rw [Pi.add_apply, ← map_add]
    congr 1
    funext
    rw [map_add]
    rfl
  map_smul' c g := by
    funext
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]
    congr 1
    funext
    rw [map_smul]
    rfl

theorem tube_prop {ε : ℝ} {x} (h : a.tube ε f x ≠ 0) :
    ∃ v, a.weight v ≠ 0 ∧ ∃ t ∈ Icc 0 ε, f (x - t • v) ≠ 0 := by
  contrapose! h
  have h0 : (0 : ℝ → E) =ᵐ[volume.restrict (Icc 0 ε)] fun t => a.push t f x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    symm
    by_contra hn
    obtain ⟨v,hv,hx⟩ := a.prop hn
    exact hx (h v hv t ht)
  change hamInt _ _ = _
  rw [hamInt_of_integrable _ ((integrable_zero ..).congr h0), ← integral_congr_ae h0]
  exact integral_zero ..

theorem per (hp : TPer f) (t : ℝ) : TPer (a.push t f) := by
  intro x k
  change hamInt _ _ = hamInt _ _
  congr 1
  funext v
  rw [add_sub_right_comm, hp]

theorem tube_per (hp : TPer f) (ε : ℝ) : TPer (a.tube ε f) := by
  intro x k
  change hamInt _ _ = hamInt _ _
  exact congrArg _ (funext fun _ => a.per hp _ x k)

theorem cont (hf : Continuous f) (t : ℝ) : Continuous (a.push t f) :=
  (a.joint_cont hf).comp (continuous_const.prodMk continuous_id)

theorem tube_eq (hf : Continuous f) (ε : ℝ) (x) :
    a.tube ε f x = ∫ t in Icc 0 ε, a.push t f x :=
  hamInt_of_integrable _ (((a.joint_cont hf).comp
    (continuous_id.prodMk continuous_const)).integrableOn_Icc)

theorem tube_bound (hf : Continuous f) {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) {ε : ℝ}
    (hε : 0 ≤ ε) (x) :
    ‖a.tube ε f x‖ ≤ a.variation * ε * r := by
  rw [tube_eq a hf, mul_right_comm]
  simpa [hε] using (norm_setIntegral_le_of_norm_le_const
    (s := Icc 0 ε) (μ := volume) isCompact_Icc.measure_lt_top
    (fun t _ => a.bound hf h t x))

theorem tube_smooth {m : ℕ∞ω} (hf : ContDiff ℝ m f) (hm : m ≤ ∞) (ε : ℝ) :
    ContDiff ℝ m (a.tube ε f) := by
  rw [funext (a.tube_eq hf.continuous ε)]
  exact (integral_smooth isCompact_Icc ((a.joint hf hm).comp (contDiff_snd.prodMk contDiff_fst))
    (ne_top_of_le_ne_top (by simp) hm)).1

theorem tube_cont (hf : Continuous f) (ε : ℝ) : Continuous (a.tube ε f) :=
  (a.tube_smooth (contDiff_zero.mpr hf) (by simp) ε).continuous

/-- Multiply the kernel by the `i`-th velocity component. -/
def vx (i : Fin n) : Kernel n where
  weight v := a.weight v * v i
  smooth := a.smooth.mul (contDiff_apply ℝ ℝ i)
  compact := a.compact.mul_right

theorem vx_sym (i j : Fin n) : (a.vx i).vx j = (a.vx j).vx i := by
  unfold vx
  congr 1
  exact funext fun _ => mul_right_comm ..

theorem vx_ne_zero {i v} (h : (a.vx i).weight v ≠ 0) : a.weight v ≠ 0 :=
  left_ne_zero_of_mul h

section
variable (hf : ContDiff ℝ 1 f)
include hf

private theorem pd_cont (i : Fin n) : Continuous (pd i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pd_tube (ε : ℝ) (i : Fin n) (x) :
    pd i (a.tube ε f) x = ∫ t in Icc 0 ε, a.push t (pd i f) x := by
  let F (p : ℝ × V n) := a.push p.1 f p.2
  obtain ⟨c, d⟩ := a.calculus hf (by simp)
  change ContDiff ℝ 1 F at c
  rw [pd, funext (a.tube_eq hf.continuous ε)]
  exact ((integral_smooth isCompact_Icc (c.comp (contDiff_snd.prodMk contDiff_fst))
    (by simp)).2 one_ne_zero x _).trans (integral_congr_ae (.of_forall fun t => by
      have h := (c.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id _))
      change fderiv ℝ (F ∘ Prod.mk t) x _ = a.push t _ x
      rw [h.fderiv,
        push_eq a (pd_cont hf i)]
      simpa only [zero_smul, sub_zero] using! d one_ne_zero (t,x) (0, Pi.single i 1)))

theorem time_deriv (x) (t : ℝ) :
    HasDerivAt (fun u => a.push u f x) (-∑ i, (a.vx i).push t (pd i f) x) t := by
  let F (p : ℝ × V n) := a.push p.1 f p.2
  obtain ⟨c,d⟩ := a.calculus hf (by simp)
  change ContDiff ℝ 1 F at c
  have h : HasDerivAt (fun u => a.push u f x) (fderiv ℝ F (t,x) (1,0)) t := by
    have hh := ((c.differentiable one_ne_zero ((fun u => (u,x)) t)).hasFDerivAt.comp (f := fun u => (u,x)) t
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const x t))).hasDerivAt
    exact hh
  convert h using 1
  unfold F
  rw [d one_ne_zero]
  simp only [push_eq _ (pd_cont hf _), one_smul, zero_sub, map_neg, smul_neg, integral_neg]
  rw [← integral_finsetSum _ (fun i _ => (a.vx i).push_integrable (pd_cont hf i) t x)]
  congr 2
  funext v
  change ∑ i, (a.weight v * v i) • fderiv ℝ f (x - t • v) (Pi.single i 1) = _
  simp only [mul_smul, ← map_smul, ← map_sum, ← Pi.single_smul,
    smul_eq_mul, mul_one, Finset.univ_sum_single]
  rfl

theorem divergence [CompleteSpace E] {ε : ℝ} (hε : 0 ≤ ε) (x) :
    ∑ i, pd i ((a.vx i).tube ε f) x = a.mass • f x - a.push ε f x := by
  have c (i) : Continuous (fun t => (a.vx i).push t (pd i f) x) :=
    ((a.vx i).joint_cont (pd_cont hf i)).comp (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => a.time_deriv hf x t)
    ((continuous_finsetSum _ (fun i _ => c i)).neg.intervalIntegrable 0 ε)
  rw [mass_eq, Pi.smul_apply, intervalIntegral.integral_of_le hε,
    integral_neg, ← integral_Icc_eq_integral_Ioc] at h
  simp only [pd_tube _ hf]
  rw [← integral_finsetSum _ (fun i _ => (c i).integrableOn_Icc), ← neg_sub, ← h, neg_neg]

end

/-! ## Symbols -/

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] {μ : Measure X} [IsLocallyFiniteMeasure μ] [SigmaFinite μ]
  [CompleteSpace E]

private theorem ray_integral {K : Set X} (hk : IsCompact K)
    (hf : Continuous f) (G : V n × X → E) (hg : Continuous G)
    (he : ∀ x, f x = ∫ z in K, G (x,z) ∂μ)
    (L : E →L[ℝ] ℝ) (k : Λ n) :
    rayAnalyze L f k = ∫ z in K, rayAnalyze L (fun x => G (x,z)) k ∂μ := by
  let M := Complex.ofRealCLM.comp L
  let H (x) (z) := osc (-k) x * M (G (x,z))
  have hi : Integrable (Function.uncurry H) (tvol.prod (μ.restrict K)) := by
    rw [tvol, Measure.prod_restrict]
    exact (((continuous_osc _).comp continuous_fst).mul
      (M.continuous.comp hg)).continuousOn.integrableOn_compact (isCompact_Icc.prod hk)
  calc
    _ = analyze (M ∘ f) k := rfl
    _ = ∫ x, ∫ z in K, H x z ∂μ ∂tvol := by
      rw [analyze_eq (integrable_tvol (M.continuous.comp hf))]
      congr 1
      funext x
      have c : Continuous (fun z => G (x,z)) :=
        hg.comp (continuous_const.prodMk continuous_id)
      unfold H
      rw [integral_const_mul, M.integral_comp_comm (c.continuousOn.integrableOn_compact hk),
        ← he]
      rfl
    _ = ∫ z in K, ∫ x, H x z ∂tvol ∂μ := integral_integral_swap hi
    _ = _ := by
      congr 1
      funext z
      exact (analyze_eq (integrable_tvol (M.continuous.comp (hg.comp
        (continuous_id.prodMk (continuous_const (y := z)))))) k).symm

end

def hat (ξ : V n) := ft (fun v => (a.weight v : ℂ)) ξ

section
variable [CompleteSpace E]

theorem push_ray (hp : TPer f) (hf : Continuous f) (t : ℝ)
    (L : E →L[ℝ] ℝ) (k : Λ n) :
    rayAnalyze L (a.push t f) k = a.hat (t • freq k) * rayAnalyze L f k := by
  let M := Complex.ofRealCLM.comp L
  rw [ray_integral (μ := volume) a.compact (a.cont hf t)
    (fun p => a.weight p.2 • f (p.1 + -(t • p.2)))
    ((a.smooth.continuous.comp continuous_snd).smul (by fun_prop))]
  · rw [hat, ft, ← integral_mul_const]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport a.weight)]
    · congr 1
      funext v
      change _ = rayAnalyze L (a.weight v • fun x => f (x + -(t • v))) k
      rw [map_smul, Pi.smul_apply]
      change _ = (a.weight v) • analyze (fun x => M (f (x + -(t • v)))) k
      rw [(hp.map M).analyze_comp_add (integrable_tvol (M.continuous.comp hf)), osc,
        dotProduct_neg, dotProduct_smul, smul_dotProduct, Complex.real_smul, smul_eq_mul,
        ← mul_assoc, mul_comm _ (a.weight v : ℂ)]
      rfl
    · intro v hv
      simp [image_eq_zero_of_notMem_tsupport hv]
  · intro x
    rw [a.push_eq hf]
    simp only [sub_eq_add_neg]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
      simp [image_eq_zero_of_notMem_tsupport hv]).symm

private theorem tube_ray (hp : TPer f) (hf : Continuous f) {ε : ℝ} (hε : 0 ≤ ε)
    (L : E →L[ℝ] ℝ) (k : Λ n) :
    rayAnalyze L (a.tube ε f) k =
      (∫ t in (0:ℝ)..ε, a.hat (t • freq k)) * rayAnalyze L f k := by
  rw [ray_integral isCompact_Icc (a.tube_cont hf ε) (fun p => a.push p.2 f p.1)
    ((a.joint_cont hf).comp (continuous_snd.prodMk continuous_fst))
    (a.tube_eq hf ε)]
  simp only [push_ray a hp hf]
  rw [integral_mul_const, intervalIntegral.integral_of_le hε, integral_Icc_eq_integral_Ioc]

end

private theorem support_complex :
    HasCompactSupport (fun v => (a.weight v : ℂ)) :=
  a.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero

private theorem smooth_hat : ContDiff ℝ ∞ a.hat :=
  contDiff_ft (Complex.continuous_ofReal.comp a.smooth.continuous) a.support_complex

theorem hat_decay (s : ℝ) :
    ∃ C > 0, ∀ ξ, ‖a.hat ξ‖ * brk ξ ^ s ≤ C := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  let g v := (a.weight v : ℂ)
  obtain ⟨B,hB⟩ := ((List.finite_length_le (Fin n) k).image
    (fun l => ∫ x, ‖pds l g x‖)).bddAbove
  have cg : ContDiff ℝ k g :=
    (Complex.ofRealCLM.contDiff.comp a.smooth).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨max 1 ((1 + Fintype.card (Fin n) : ℝ) ^ k * B),
    zero_lt_one.trans_le (le_max_left ..), fun ξ => ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_brk ξ) hk.le) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (le_max_right ..)
  rw [Real.rpow_natCast]
  simpa only [one_smul] using! norm_ft_decay_of_integrable (B := B) one_pos cg
    (integrable_pds cg a.support_complex)
    (fun l hl => by rw [inv_one, one_pow, mul_one]; exact hB ⟨l,hl,rfl⟩) ξ

theorem hat_zero : a.hat 0 = a.mass := by
  simp [hat, ft, mass, cis]
  exact Complex.ofRealCLM.integral_comp_comm a.integrable

private theorem hat_bd : ∃ C > 0, ∀ ξ, ‖a.hat ξ‖ ≤ C := by
  simpa using a.hat_decay 0

private theorem scale {t : ℝ} (ht : t ∈ Icc 0 1) (ξ : V n) :
    t * brk ξ ≤ brk (t • ξ) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t; rw [zero_mul]; exact brk_nonneg _
  rw [← le_inv_mul_iff₀ h]
  simpa only [inv_smul_smul₀ h.ne'] using brk_smul_le ((one_le_inv₀ h).mpr ht.2)
    (abs_of_nonneg (inv_pos.mpr h).le).le (t • ξ)

private theorem hat_diff {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∃ C > 0, ∀ ξ t, 0 < t → ‖a.hat 0 - a.hat (t • ξ)‖ ≤ C * (t * brk ξ) ^ s := by
  obtain ⟨B,hB,h⟩ := a.hat_bd
  obtain ⟨L,hL⟩ := a.smooth_hat.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall ..) (isCompact_closedBall (0 : V n) 1)
  refine ⟨max (B+B) L, by positivity, fun ξ t ht => ?_⟩
  have hx := mul_pos ht (brk_pos ξ)

  rcases le_total 1 (t * brk ξ) with h1 | h1
  · refine (norm_sub_le ..).trans ((add_le_add (h _) (h _)).trans ((le_max_left _ (L:ℝ)).trans ?_))
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1 hs.1)
  have hv : ‖t • ξ‖ ≤ t * brk ξ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (norm_le_brk ξ) ht.le
  rw [← dist_eq_norm]
  refine (hL.dist_le_mul _ (by simp) _ (by simpa using hv.trans h1)).trans ?_
  refine mul_le_mul (le_max_right ..) ?_ dist_nonneg (by positivity)
  rw [dist_zero_left]
  exact hv.trans (by simpa using Real.rpow_le_rpow_of_exponent_ge hx h1 hs.2)

private theorem kernel_integral {X C d e : ℝ} (hX : 0 < X) (hC : 0 < C)
    (hd : 0 ≤ d) (hde : d ≤ e) :
    IntervalIntegrable (fun t => C * X / (1+t*X)^2) volume d e ∧
    (∫ t in d..e, C * X / (1+t*X)^2) ≤ C := by
  have pos (t) (ht : t ∈ uIcc d e) : 0 < 1+t*X := by
    rw [uIcc_of_le hde] at ht
    have := hd.trans ht.1
    positivity
  have hi : IntervalIntegrable (fun t => C * X / (1+t*X)^2) volume d e :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      (fun t ht => (sq_pos_of_pos (pos t ht)).ne'))
  have der (t) (ht : t ∈ uIcc d e) :
      HasDerivAt (fun y => -C / (1+y*X)) (C * X / (1+t*X)^2) t := by
    simpa using (hasDerivAt_const t (-C)).fun_div
      (((hasDerivAt_id' t).mul_const X).const_add 1) (pos t ht).ne'
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der hi]
  refine (sub_le_sub_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le)
    (pos e right_mem_uIcc).le) _).trans ?_
  rw [neg_div, zero_sub, neg_neg]
  exact div_le_self hC.le (le_add_of_nonneg_right (by positivity))

private theorem hat_time (ξ) : Continuous (fun t : ℝ => a.hat (t • ξ)) :=
  a.smooth_hat.continuous.comp (by fun_prop)

private theorem tube_decay (p : ℕ) :
    ∃ C > 0, ∀ ξ d e, 0 ≤ d → d ≤ e → e ≤ 1 →
      ‖∫ t in d..e, a.hat (t • ξ)‖ * (brk ξ ^ (p+1) * d^p) ≤ C := by
  obtain ⟨B,hB,h⟩ := a.hat_decay ((p+2:ℕ):ℝ)
  simp only [Real.rpow_natCast] at h
  refine ⟨B * 4, by positivity, fun ξ d e hd hde he => ?_⟩
  let X := brk ξ
  have hx : 0 < X := brk_pos ξ
  change _ * (X ^ _ * _) ≤ _
  obtain ⟨hi,hint⟩ := kernel_integral hx (mul_pos hB (by norm_num : (0:ℝ) < 4)) hd hde
  refine (mul_le_mul_of_nonneg_right
    (intervalIntegral.norm_integral_le_integral_norm hde) (by positivity)).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  refine le_trans (intervalIntegral.integral_mono_on hde
    (((a.hat_time ξ).norm.mul continuous_const).intervalIntegrable ..) hi (fun t ht => ?_)) hint
  have ht' := hd.trans ht.1
  let Y := brk (t • ξ)
  have hy : 0 < Y := brk_pos _
  have sc : t*X ≤ Y := scale ⟨ht', ht.2.trans he⟩ ξ
  have scd := (mul_le_mul_of_nonneg_right ht.1 hx.le).trans sc
  have sc' : 1+t*X ≤ 2*Y := by rw [two_mul]; exact add_le_add (one_le_brk _) sc
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ‖a.hat (t • ξ)‖ * X * (d*X)^p * (1+t*X)^2 := by ring
    _ ≤ ‖a.hat (t • ξ)‖ * X * Y^p * (2*Y)^2 := by gcongr
    _ = (‖a.hat (t • ξ)‖ * Y^(p+2)) * 4 * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h _) (by norm_num)) hx.le

/-! ## Operator bounds -/

local notation:max "H " s:max => torGauge (n := n) (E := E) (sob s)

private theorem op_mult {s t c : ℝ} {S : (V n → E) → (V n → E)} (hc : 0 ≤ c)
    (hp : ∀ f, TPer f → TPer (S f))
    (hs : ∀ f, Continuous f → Continuous (S f))
    (μ : Λ n → ℂ)
    (hm : ∀ f, TPer f → Continuous f → ∀ L k,
      rayAnalyze L (S f) k = μ k * rayAnalyze L f k)
    (h : ∀ k, ‖μ k‖ * brk (freq k) ^ (t-s) ≤ c) :
    (H s).op (H t) S c := by
  refine ⟨hc, fun f r (hf : TorBall _ f r) => ⟨hp _ hf.per, hs _ hf.continuous,
    mul_nonneg hc hf.nonneg, fun L => ?_⟩⟩
  change Ball _ (rayAnalyze L _) _
  rw [mul_left_comm]
  refine (hf.ray L).dom_mul hc fun k => ?_
  rw [hm _ hf.per hf.continuous, norm_mul, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_comm _ ‖μ k‖, sob_apply, sob_apply,
    ← div_le_iff₀ (Real.rpow_pos_of_pos (brk_pos _) _), mul_div_assoc,
    ← Real.rpow_sub (brk_pos _)]
  exact h k

variable [CompleteSpace E]

theorem tube_gain (s : ℝ) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H (s+1)) (a.tube ε) C := by
  obtain ⟨C,hC,h⟩ := a.tube_decay 0
  refine ⟨C,hC,fun ε hε =>
    op_mult hC.le (fun _ hp => a.tube_per hp _) (fun _ hf => a.tube_cont hf _)
      (fun k => ∫ t in 0..ε, a.hat (t • freq k))
      (fun _ hp hf => a.tube_ray hp hf hε.1.le) (fun k => ?_)⟩
  simpa using h (freq k) 0 ε le_rfl hε.1.le hε.2

theorem tube_small (s : ℝ) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H s) (a.tube ε) (C * ε) := by
  obtain ⟨C,hC,h⟩ := a.hat_bd
  refine ⟨C,hC,fun ε hε =>
    op_mult (mul_nonneg hC.le hε.1.le) (fun _ hp => a.tube_per hp _)
      (fun _ hf => a.tube_cont hf _)
      (fun k => ∫ t in 0..ε, a.hat (t • freq k))
      (fun _ hp hf => a.tube_ray hp hf hε.1.le) (fun k => ?_)⟩
  rw [sub_self, Real.rpow_zero, mul_one]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => h _)).trans ?_
  rw [sub_zero, abs_of_pos hε.1]

theorem tube_outside :
    ∃ C > 0, ∀ δ ∈ Ioc 0 1, (H 0).op (H 3) (a.tube (E := E) 1 - a.tube (E := E) δ) (C * (δ^2)⁻¹) := by
  obtain ⟨C,hC,h⟩ := a.tube_decay 2
  refine ⟨C,hC,fun δ hδ =>
    op_mult (by positivity)
      (fun _ hp => (a.tube_per hp _).sub (a.tube_per hp _))
      (fun _ hf => (a.tube_cont hf _).sub (a.tube_cont hf _))
      (fun k => ∫ t in δ..1, a.hat (t • freq k)) (fun f hp hf L k => ?_) (fun k => ?_)⟩
  · have c := a.hat_time (freq k)
    rw [Pi.sub_apply, map_sub, Pi.sub_apply, a.tube_ray hp hf zero_le_one,
      a.tube_ray hp hf hδ.1.le,
      ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 δ)
        (c.intervalIntegrable δ 1),
      add_mul, add_sub_cancel_left]
  · rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hδ.1), mul_assoc, sub_zero]
    norm_cast
    exact h (freq k) δ 1 hδ.1.le hδ.2 le_rfl

theorem push_gain (s t : ℝ) (hst : s ≤ t) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H t) (a.push ε) (C * ε⁻¹ ^ (t-s)) := by
  obtain ⟨C,hC,h⟩ := a.hat_decay (t-s)
  refine ⟨C,hC,fun ε hε =>
    op_mult (by have := hε.1; positivity)
      (fun _ hp => a.per hp _) (fun _ hf => a.cont hf _)
      (fun k => a.hat (ε • freq k)) (fun _ hp hf => a.push_ray hp hf _) (fun k => ?_)⟩
  rw [Real.inv_rpow hε.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε.1 _),
    mul_assoc, ← Real.mul_rpow (brk_nonneg _) hε.1.le, mul_comm _ ε]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hε.1.le (brk_nonneg _))
    (scale ⟨hε.1.le,hε.2⟩ _) (sub_nonneg.mpr hst)) (norm_nonneg _)).trans (h _)

theorem push_smoothing (s t : ℝ) {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    ((H s).op (H t)).mem (a.push ε) := by
  obtain ⟨C,_,h⟩ := a.push_gain (E := E) s (max s t) (le_max_left ..)
  exact ⟨_, (h ε hε).1, fun _ _ hf =>
    TorBall.wmono ((h ε hε).2 hf) (sob_mono (le_max_right ..))⟩

theorem step (ha : a.mass = 1) :
    Step (E := E) (tsupport a.weight) (fun R => a.push R⁻¹) where
  prop _ _ _ _ _ _ h := by
    obtain ⟨v,hv,hx⟩ := a.prop h
    exact ⟨v,subset_closure hv,hx⟩
  bound s t hst := by
    obtain ⟨C,hC,h⟩ := a.push_gain (E := E) s t hst
    refine ⟨C,hC,fun R hR => ?_⟩
    simpa using h R⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hR⟩
  err s t hts hst := by
    obtain ⟨C,hC,h⟩ := a.hat_diff (s := s-t) ⟨by linarith, by linarith⟩
    refine ⟨C,hC,fun R hR =>
      op_mult (by positivity)
        (fun _ hp => hp.sub (a.per hp _)) (fun _ hf => hf.sub (a.cont hf _))
        (fun k => a.hat 0 - a.hat (R⁻¹ • freq k)) (fun _ hp hf L k => ?_) (fun k => ?_)⟩
    · rw [hat_zero, ha, Complex.ofReal_one, sub_mul, one_mul, map_sub, Pi.sub_apply,
        a.push_ray hp hf]
    · have hR' : 0 < R := by positivity
      rw [show t-s = -(s-t) by ring, Real.rpow_neg (brk_nonneg _),
        Real.rpow_neg hR'.le, ← div_eq_mul_inv _ (brk _ ^ _),
        div_le_iff₀ (Real.rpow_pos_of_pos (brk_pos _) _),
        ← Real.inv_rpow hR'.le, mul_assoc,
        ← Real.mul_rpow (inv_nonneg.mpr hR'.le) (brk_nonneg _)]
      exact h _ _ (by positivity)

end Kernel

/-! ## Symmetric solution

Matched velocity moments allow us to gain symmetry in the same construction.
For each input component `k`, take a kernel with first moments `e_k`.
Multiply by `v_i` for output row `i`; `Kernel.divergence` then contributes
another factor `v_j` in column `j`.
-/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

structure Moments (n : ℕ) where
  K : Set (V n)
  compact : IsCompact K
  a : Fin n → Kernel n
  support (k) : Function.support (a k).weight ⊆ K
  moments (i k) : ((a k).vx i).mass = if i = k then 1 else 0

namespace Moments
open SmoothBranching.Extensions

theorem exists_subset {U : Set (V n)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ m : Moments n, m.K ⊆ U := by
  obtain ⟨b,hb,hs⟩ := Kernel.exists_mass ho hne
  have h (k) : Function.support (-pd k b.weight) ⊆ tsupport b.weight := by
    intro v hv
    apply tsupport_fderiv_subset ℝ
    refine subset_closure fun e => hv ?_
    rw [Pi.neg_apply, pd, e, zero_apply, neg_zero]
  let a k : Kernel n :=
    ⟨_, (b.smooth.pd k (by simp)).neg, .of_support_subset_isCompact b.compact (h k)⟩
  refine ⟨⟨_,b.compact,a,h,fun i k => ?_⟩,hs⟩
  let L : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let e : V n := Pi.single k 1
  change ∫ v, -(fderiv ℝ b.weight v) e * L v = _
  simp only [neg_mul, integral_neg]
  rw [← integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable _ _ (b.vx i).integrable
      (g := L) (fun x _ => b.smooth.differentiable (by simp) x)
      (fun _ _ => L.differentiableAt)]
  · simp only [L.fderiv, integral_mul_const]
    change b.mass * (Pi.single k 1 : V n) i = _
    rw [hb, one_mul, Pi.single_apply]
  · apply integrable_neg_iff.mp
    change Integrable (fun x => -(fderiv ℝ b.weight x e * L x))
    simpa only [← neg_mul] using! ((a k).vx i).integrable
  · simp only [L.fderiv]
    exact b.integrable.mul_const _

variable (m : Moments n)

def P (ε : ℝ) : (V n → V n) →ₗ[ℝ] (V n → Mat n n) where
  toFun f x := Matrix.of fun i j =>
    ∑ k, (((m.a k).vx i).vx j).tube ε (fun y => f y k) x
  map_add' f g := by
    ext x i j
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.of_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      congrFun (map_add _ (fun y => f y k) (fun y => g y k)) x
  map_smul' c f := by
    ext x i j
    simp only [Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply,
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ =>
      congrFun (map_smul _ c (fun y => f y k)) x

def B (ε : ℝ) : (V n → V n) →ₗ[ℝ] (V n → V n) where
  toFun f x i := ∑ k, ((m.a k).vx i).push ε (fun y => f y k) x
  map_add' f g := by
    ext x i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      congrFun (map_add _ (fun y => f y k) (fun y => g y k)) x
  map_smul' c f := by
    ext x i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ =>
      congrFun (map_smul _ c (fun y => f y k)) x

theorem P_apply (ε f x i j) :
    m.P ε f x i j = ∑ k, (((m.a k).vx i).vx j).tube ε (fun y => f y k) x := rfl

theorem B_apply (ε f x i) :
    m.B ε f x i = ∑ k, ((m.a k).vx i).push ε (fun y => f y k) x := rfl

theorem P_entry (ε f i j) :
    (fun x => m.P ε f x i j) =
      ∑ k, (((m.a k).vx i).vx j).tube ε (fun y => f y k) :=
  funext fun _ => by rw [Finset.sum_apply]; rfl

theorem B_entry (ε f i) :
    (fun x => m.B ε f x i) =
      ∑ k, ((m.a k).vx i).push ε (fun y => f y k) :=
  funext fun _ => by rw [Finset.sum_apply]; rfl

theorem symm (ε f x) : (m.P ε f x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, P_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Kernel.vx_sym]

variable {ε : ℝ} {f : V n → V n}

theorem prop_P {x} (h : m.P ε f x ≠ 0) :
    ∃ v ∈ m.K, ∃ t ∈ Icc 0 ε, f (x - t • v) ≠ 0 := by
  contrapose! h
  ext i j
  rw [P_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_contra hn
  obtain ⟨v,hv,t,ht,hn⟩ := Kernel.tube_prop _ hn
  exact hn (congrFun (h v (m.support k
    (Kernel.vx_ne_zero _ (Kernel.vx_ne_zero _ hv))) t ht) k)

theorem prop_B {x} (h : m.B ε f x ≠ 0) : ∃ v ∈ m.K, f (x - ε • v) ≠ 0 := by
  contrapose! h
  ext i
  rw [B_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_contra hn
  obtain ⟨v,hv,hn⟩ := Kernel.prop _ hn
  exact hn (congrFun (h v (m.support k (Kernel.vx_ne_zero _ hv))) k)

theorem smooth_P {l : ℕ∞ω} (hf : ContDiff ℝ l f) (hl : l ≤ ∞) (ε : ℝ) :
    ContDiff ℝ l (m.P ε f) := by
  change ContDiff ℝ l (fun x i j => m.P ε f x i j)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [P_apply]
  exact ContDiff.sum fun k _ => Kernel.tube_smooth _ (contDiff_pi.mp hf k) hl ε

theorem smooth_B (hf : Continuous f) (hε : ε ≠ 0) :
    ContDiff ℝ ∞ (m.B ε f) := by
  refine contDiff_pi.mpr fun i => ?_
  simp only [B_apply]
  exact ContDiff.sum fun k _ =>
    Kernel.smoothing _ (continuous_pi_iff.mp hf k) hε

theorem per_P (hp : TPer f) (ε : ℝ) : TPer (m.P ε f) := by
  intro x l
  ext i j
  rw [P_apply, P_apply]
  exact Finset.sum_congr rfl fun k _ =>
    Kernel.tube_per _ (hp.map (fun v => v k)) ε x l

theorem identity (hε : 0 ≤ ε) (hf : ContDiff ℝ 1 f) (x) (i) :
    ∑ j, pd j (m.P ε f) x i j = f x i - m.B ε f x i := by
  let g k y := f y k
  have hg (k) : ContDiff ℝ 1 (g k) := contDiff_pi.mp hf k
  let w x i j := m.P ε f x i j
  have d : DifferentiableAt ℝ w x :=
    (m.smooth_P hf (by simp) ε).differentiable one_ne_zero x
  have e (j) : pd j w x i j =
      ∑ k, pd j ((((m.a k).vx i).vx j).tube ε (g k)) x := by
    rw [← pd_apply d, ← pd_apply (differentiableAt_pi.mp d i)]
    unfold w
    simp only [P_apply]
    exact pd_fun_sum fun k _ =>
      (Kernel.tube_smooth _ (hg k) (by simp) ε).differentiable one_ne_zero x
  change ∑ j, pd j w x i j = _
  simp only [e]
  rw [Finset.sum_comm, B_apply]
  simp only [Kernel.divergence _ (hg _) hε, Finset.sum_sub_distrib, moments]
  simp [g]

private theorem uniform_sum {I : Type} [Finite I] (c : I → Fin n → ℝ) :
    ∃ C > 0, ∀ i, ∑ k, c i k ≤ C := by
  obtain ⟨B,hB⟩ := (finite_range (fun i => ∑ k, c i k)).bddAbove
  exact ⟨max 1 B, by positivity, fun i => (hB (mem_range_self i)).trans (le_max_right ..)⟩

theorem sup_P : ∃ C > 0, ∀ ε ≥ 0, ∀ ⦃f⦄, Continuous f →
    ∀ ⦃r⦄, (∀ x, ‖f x‖ ≤ r) → ∀ x, ‖m.P ε f x‖ ≤ C * ε * r := by
  obtain ⟨C,hC,h⟩ := uniform_sum (fun ij : Fin n × Fin n => fun k =>
    (((m.a k).vx ij.1).vx ij.2).variation)
  refine ⟨C,hC,fun ε hε f hf r hb x => ?_⟩
  have hr := (norm_nonneg _).trans (hb x)
  change ‖fun i j => m.P ε f x i j‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [P_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun k _ => Kernel.tube_bound _ (continuous_pi_iff.mp hf k)
      (fun y => (norm_le_pi_norm (f y) k).trans (hb y)) hε x)).trans ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h (i,j)) hε) hr

local notation:max "H " s:max => torGauge (n := n) (sob s)

theorem smoothing (s t : ℝ) (hε : ε ∈ Ioc 0 1) :
    ((H s).op (H t)).mem (m.B ε) := by
  choose c hc using fun i k => ((m.a k).vx i).push_smoothing (E := ℝ) s t hε
  obtain ⟨C,hC,h⟩ := uniform_sum c
  refine ⟨C,hC.le,fun f r (hf : TorBall _ f r) =>
    tor_pi_exact.mpr ⟨mul_nonneg hC.le hf.nonneg, fun i => ?_⟩⟩
  rw [B_entry]
  refine (TorBall.sum (fun k _ => (hc i k).2 ((tor_pi_exact.mp hf).2 k))).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h i) hf.nonneg

private theorem P_est {s t : ℝ}
    (b : ℝ → ℝ) (hb : ∀ ε ∈ Ioc 0 1, 0 ≤ b ε)
    (u : Kernel n → ℝ → (V n → ℝ) → (V n → ℝ))
    (hu : ∀ a, ∃ c > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H t) (u a ε) (c * b ε))
    (w : ℝ → (V n → V n) → (V n → Mat n n))
    (he : ∀ ε f i j, (fun x => w ε f x i j) =
      ∑ k, u (((m.a k).vx i).vx j) ε (fun x => f x k)) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 1, (H s).op (H t) (w ε) (C * b ε) := by
  choose c _ hc using hu
  obtain ⟨C,hC,h⟩ := uniform_sum (fun ij : Fin n × Fin n => fun k =>
    c (((m.a k).vx ij.1).vx ij.2))
  refine ⟨C,hC,fun ε hε => ?_⟩
  have h' := mul_nonneg hC.le (hb ε hε)
  refine ⟨h',fun f r (hf : TorBall _ f r) => ?_⟩
  change TorBall _ (fun x i j => w ε f x i j) _
  refine tor_pi_exact.mpr ⟨mul_nonneg h' hf.nonneg, fun i =>
    tor_pi_exact.mpr ⟨mul_nonneg h' hf.nonneg, fun j => ?_⟩⟩
  rw [he]
  refine (TorBall.sum (fun k _ => (hc _ ε hε).2 ((tor_pi_exact.mp hf).2 k))).mono ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h (i,j)) (hb ε hε)) hf.nonneg

theorem pipe : Pipe m.K m.P m.B where
  symm := m.symm
  identity _ hε _ _ hf := m.identity hε.1.le hf
  prop_P _ _ _ _ _ _ := m.prop_P
  prop_B _ _ _ _ _ _ := m.prop_B
  smoothing s t _ := m.smoothing s t
  sup := by
    obtain ⟨C,hC,h⟩ := m.sup_P
    refine ⟨C,hC,fun ε hε f hp hf r hb =>
      ⟨⟨?_, m.per_P hp ε⟩, h ε hε.1.le hf hb⟩⟩
    exact (m.smooth_P (contDiff_zero.mpr hf) (by simp) ε).continuous
  small s := m.P_est (fun ε => ε) (fun _ h => h.1.le)
    (fun a ε => a.tube ε) (fun a => a.tube_small s) (fun ε => m.P ε) m.P_entry
  gain s := by
    simpa only [mul_one] using m.P_est (s := s) (t := s+1)
      (fun _ => 1) (fun _ _ => zero_le_one)
      (fun a ε => a.tube ε) (fun a => by simpa only [mul_one] using a.tube_gain (E := ℝ) s)
      (fun ε => m.P ε) m.P_entry
  outside := by
    refine m.P_est (fun δ => (δ^2)⁻¹) (fun _ _ => by positivity)
      (fun a δ f => a.tube 1 f - a.tube δ f) (fun a => a.tube_outside)
      (fun δ f => m.P 1 f - m.P δ f) (fun δ f i j => ?_)
    rw [Finset.sum_sub_distrib, ← P_entry, ← P_entry]
    rfl

end Moments

theorem api : API where
  pipe _ _ ho hne := by
    obtain ⟨m,h⟩ := Moments.exists_subset ho hne
    exact ⟨_,m.compact,h,_,_,m.pipe⟩
  step _ F _ _ _ _ ho hne := by
    let := FiniteDimensional.complete ℝ F
    obtain ⟨a,ha,h⟩ := Kernel.exists_mass ho hne
    exact ⟨_,a.compact,h,_,a.step ha⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Tube.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tube
