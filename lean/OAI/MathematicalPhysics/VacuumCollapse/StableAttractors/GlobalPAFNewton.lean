module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFApprox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Inverting ∆ by Newton potential in AF weighted spaces

As in [V], P3. We use two weights:

* solution weight −1/2: ∆u = f;
* solution weight −3/2: ∆u = f − m ∆g₁, with the integral determining
  the coefficient m. This finite-rank error suffices.

We work at high orders and need only a right inverse. Construct it on
compact tests by convolution; in the strong case the kernel formula
subtracts the troublesome mean. The main estimate is for point values
in arbitrary rescaled charts. Instead of a dyadic sum directly we use
slowly varying envelopes and an integrable majorant. Use local elliptic
regularity for all higher-order estimates, and pass to completion.

See `Decay.pot`, `Decay.lap_pot`, `Decay.pot_dom` and `Decay.pot_local`
for the resulting operator, equation and bounds. We also develop some
tools for bounded linear operators on the raw spaces (`RawSpace.BLinear`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Dominance
open Set Filter Gauge MeasureTheory Global.Elliptic AFWeight
open AFData (g1 mass_profile_contDiff)
open scoped Topology ContDiff Accelerate FastAdditive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace AFWeight

section calculus
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : X 3} {u v : X 3 → E}

theorem lap_sub (hu : CAt 2 u x) (hv : CAt 2 v x) :
    lap (u - v) x = lap u x - lap v x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => pds_sub [i, i] hu hv

theorem lap_clm (hu : CAt 2 u x) (L : E →L[ℝ] F) :
    lap (fun x => L (u x)) x = L (lap u x) := by
  unfold lap
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => pds_clm L [i, i] hu

theorem lap_smul (hu : CAt 2 u x) (r : ℝ) : lap (r • u) x = r • lap u x :=
  lap_clm hu (r • ContinuousLinearMap.id ℝ E)

theorem lap_smul_const {f : X 3 → ℝ} (hf : CAt 2 f x) (a : E) :
    lap (fun x => f x • a) x = lap f x • a :=
  lap_clm hf ((ContinuousLinearMap.id ℝ ℝ).smulRight a)

theorem lap_dilate (u : X 3 → E) (r : ℝ) (x : X 3) :
    lap (fun x => u (r • x)) x = (r^2) • lap u (r • x) := by
  unfold lap
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (pds_comp_smul [i, i] u r) x

theorem smooth_pd (hu : ContDiff ℝ ∞ u) (i) : ContDiff ℝ ∞ (pd i u) :=
  contDiff_iff_contDiffAt.2 fun _ => CAt.pd hu.contDiffAt i (by simp)

theorem smooth_lap (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) :=
  ContDiff.sum fun i _ => smooth_pd (smooth_pd hu i) i

theorem cAt₂ (hu : ContDiff ℝ ∞ u) : CAt 2 u x :=
  CAt.lower hu.contDiffAt le_top

theorem compact_pd (hu : HasCompactSupport u) (i) : HasCompactSupport (pd i u) :=
  (hu.fderiv ℝ).comp_left (g := fun (A : X 3 →L[ℝ] E) => A (axis _ i)) rfl

/-- Vector-valued test function. -/
structure Test (u : X 3 → E) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u

def tests (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (X 3 → E) where
  carrier := {f | Test f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' r _ hf := ⟨hf.1.const_smul r, hf.2.smul_left⟩

theorem Test.int (hu : Test u) : Integrable u :=
  hu.1.continuous.integrable_of_hasCompactSupport hu.2

theorem Test.pd (hu : Test u) (i) : Test (pd i u) :=
  ⟨smooth_pd hu.1 i, compact_pd hu.2 i⟩

theorem Test.lap (hu : Test u) : Test (lap u) := by
  have h : Global.Elliptic.lap u = ∑ i, StableAttractors.pd i (StableAttractors.pd i u) := by ext; simp [Global.Elliptic.lap]
  rw [h]
  exact (tests E).sum_mem fun i _ => (hu.pd i).pd i

theorem Test.has [FiniteDimensional ℝ E] {m : Mode} {j : ℕ}
    {δ : ℝ} {f : X 3 → E} (hf : Test f) : (space m j δ E).Has f :=
  smooth_has hf.compact hf.smooth

theorem Test.times {p : X 3 → ℝ} (hp : Test p) (w : E) :
    Test (fun x => p x • w) :=
  ⟨hp.smooth.smul contDiff_const, hp.compact.smul_right⟩

end calculus

/-! ## The kernel and its normalization -/

def K (x : X 3) : ℝ := (len x)⁻¹

theorem K_smul (x : X 3) {r : ℝ} (hr : 0 < r) : K (r • x) = r⁻¹ * K x := by
  rw [K, K, len_smul, abs_of_pos hr, mul_inv]

theorem pd_len {x : X 3} (hx : x ≠ 0) (i) : pd i len x = x i / len x := by
  rw [pd, fderiv_len hx, axis_pi, dotProduct_single_one]

theorem pd_K {x : X 3} (hx : x ≠ 0) (i) : pd i K x = - x i / len x ^ 3 := by
  unfold K
  rw [pd_scalar i (hasDerivAt_inv (len_ne_zero.2 hx)) (differentiableAt_len hx), pd_len hx]
  field_simp

theorem lap_K {x : X 3} (hx : x ≠ 0) : lap K x = 0 := by
  have sq (i) : pd i (pd i K) x = -1 / len x^3 + (3 / len x^5) * x i ^ 2 := by
    let g (r : ℝ) := -(r^3)⁻¹
    have hd := ((hasDerivAt_pow 3 (len x)).inv (by positivity)).neg
    have he : pd i K =ᶠ[𝓝 x] fun y => y i * g (len y) :=
      (eventually_ne_nhds hx).mono fun y hy => by rw [pd_K hy]; simp [g, div_eq_mul_inv]
    have hc : pd i (fun y => y i) x = 1 := by
      simpa [pd_id] using (pd_apply i (f := fun y => y) (x := x) differentiableAt_id i)
    have hl := differentiableAt_len hx
    rw [pd_congr i he,
        pd_mul i (by fun_prop) (show DifferentiableAt ℝ (fun y => g (len y)) x from
          hd.differentiableAt.comp x hl),
        pd_scalar i (g := g) hd hl, pd_len hx, hc]
    simp only [g, Nat.reduceSub, Nat.cast_ofNat]
    field_simp
  simp_rw [lap, sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← len_sq]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem g1_far {x : X 3} (hx : 2 ≤ len x) : g1 x = K x := by
  rw [g1, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ len x - 1), one_div]
  rfl

theorem g1_ev {x : X 3} (hx : 2 < len x) : g1 =ᶠ[𝓝 x] K :=
  (continuous_len.continuousAt.eventually (lt_mem_nhds hx)).mono fun [_] h => g1_far (le_of_lt h)

theorem pd_g1_far {x : X 3} (hx : 2 < len x) (i) :
    pd i g1 x = - x i / len x^3 := by
  rw [pd_congr i (g1_ev hx), pd_K (len_pos.mp (by linarith))]

theorem lap_g1_far {x : X 3} (hx : 2 < len x) : lap g1 x = 0 := by
  rw [← lap_K (x := x) (len_pos.mp (by linarith))]
  exact Finset.sum_congr rfl fun i _ => pd_congr _ (pd_congr_ev i (g1_ev hx))

theorem compact_lap_g1 : HasCompactSupport (lap g1) :=
  .of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (lap_g1_far (h.trans_le (norm_le_len _)))

theorem lap_g1_integrable : Integrable (lap g1) :=
  (smooth_lap mass_profile_contDiff).continuous.integrable_of_hasCompactSupport compact_lap_g1

def charge : ℝ := ∫ x, lap g1 x

theorem charge_neg : charge < 0 := by
  let a : X 3 := fun _ => -3
  let b : X 3 := fun _ => 3
  have hd i := smooth_pd mass_profile_contDiff i
  have e := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) a b
    (fun _ => by norm_num [a, b]) (fun i => pd i g1)
    (fun i => fderiv ℝ (pd i g1)) ∅ countable_empty
    (fun i => (hd i).continuous.continuousOn)
    (fun x _ i => ((hd i).differentiable (by simp) x).hasFDerivAt)
    lap_g1_integrable.integrableOn
  change ∫ x in Icc a b, lap g1 x = _ at e
  have hz x (hx : x ∉ Icc a b) : lap g1 x = 0 := by
    apply lap_g1_far
    by_contra! h
    have t i := abs_le.mp ((abs_apply_le_len x i).trans (show len x ≤ 3 by linarith only [h]))
    exact hx ⟨fun i => (t i).1, fun i => (t i).2⟩
  rw [charge, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, e]
  refine Finset.sum_neg (fun i _ => sub_neg.mpr (lt_of_le_of_lt
    (integral_nonpos (fun x => ?_)) ?_)) Finset.univ_nonempty
  · have h := abs_apply_le_len (i.insertNth (b i) x : X 3) i
    rw [Fin.insertNth_apply_same, abs_of_pos (by norm_num [b])] at h
    rw [pd_g1_far ((show 2 < b i by norm_num [b]).trans_le h), Fin.insertNth_apply_same]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num [b]) (by positivity)
  · have hp (x : X 2) : 0 < pd i g1 (i.insertNth (a i) x) := by
      have h := abs_apply_le_len (i.insertNth (a i) x : X 3) i
      rw [Fin.insertNth_apply_same] at h
      have l := (show 2 < |a i| by norm_num [a]).trans_le h
      rw [pd_g1_far l, Fin.insertNth_apply_same]
      exact div_pos (by norm_num [a]) (pow_pos ((by norm_num : (0 : ℝ) < 2).trans l) _)
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
      ((hd i).continuous.comp
        (continuous_const.finInsertNth i continuous_id)).integrableOn_Icc).mpr
    rw [(show Function.support _ = univ from
        eq_univ_of_forall fun x => Function.mem_support.mpr (hp x).ne'), Measure.restrict_apply_univ,
      Real.volume_Icc_pi]
    norm_num [a, b]

theorem dim3 : Module.finrank ℝ (X 3) = 3 := by simp [X]

theorem kernel_loc : LocallyIntegrable K volume := by
  apply locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) (by simp) (by norm_num [dim3])
    _ continuous_len.measurable.inv.aestronglyMeasurable
  filter_upwards with x
  by_cases h : x = 0
  · simp [h]
  simpa [K, Real.rpow_neg (norm_nonneg x)] using
    one_div_le_one_div_of_le (norm_pos_iff.mpr h) (norm_le_len x)

theorem integral_dilate (f : X 3 → E) {r : ℝ} (hr : 0 < r) :
    ∫ x, f x = ∫ x, r^3 • f (r • x) := by
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le),
    dim3, smul_inv_smul₀ (by positivity : r^3 ≠ 0)]

section
variable {g : X 3 → ℝ} {f : X 3 → E}

private theorem integ (hg : ContDiff ℝ ∞ g) (hf : Test f) : Integrable (fun x => g x • f x) :=
  (hg.continuous.smul hf.smooth.continuous).integrable_of_hasCompactSupport hf.compact.smul_left

theorem ibp (hg : ContDiff ℝ ∞ g) (hf : Test f) (i) :
    ∫ x, g x • pd i f x = -∫ x, pd i g x • f x :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integ (smooth_pd hg i) hf)
    (integ hg (hf.pd i))
    (integ hg hf)
    (fun _ _ => hg.differentiable (by simp) _)
    (fun _ _ => hf.smooth.differentiable (by simp) _)

theorem ibp_lap (hg : ContDiff ℝ ∞ g) (hf : Test f) :
    ∫ x, g x • lap f x = ∫ x, lap g x • f x := by
  simp_rw [lap, Finset.smul_sum, Finset.sum_smul]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ibp hg (hf.pd i),
        ibp (smooth_pd hg i) hf, neg_neg]
  · exact fun i _ => integ (smooth_pd (smooth_pd hg i) i) hf
  · exact fun i _ => integ hg ((hf.pd i).pd i)

/-- Regularize at radius 1/t. -/
private def reg (t : ℝ) : X 3 → ℝ := t • (fun x => g1 (t • x))

private theorem smooth_reg (t) : ContDiff ℝ ∞ (reg t) :=
  (mass_profile_contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : X 3 => t • x))).const_smul t

private theorem reg_le {t : ℝ} (ht : 0 < t) (x : X 3) : ‖reg t x‖ ≤ ‖K x‖ := by
  have e : reg t x = Real.smoothTransition (len (t • x) - 1) * K x := by
    simp only [reg, Pi.smul_apply, smul_eq_mul, g1, K, len_smul, abs_of_pos ht,
      div_eq_mul_inv, mul_inv]
    field_simp
  rw [e, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem ae_ne (x : X 3) : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]

private theorem reg_limit (hf : Test f) :
    Tendsto (fun t => ∫ x, reg t x • f x) atTop (𝓝 (∫ x, K x • f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun t => (integ (smooth_reg t) hf).aestronglyMeasurable) ?_
    (kernel_loc.integrable_smul_right_of_hasCompactSupport hf.smooth.continuous hf.compact).norm ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    filter_upwards with x
    simp only [norm_smul]
    gcongr
    exact reg_le ht x
  · filter_upwards [ae_ne (0 : X 3)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 / len x)] with t ht he
    have h : 2 ≤ len (t • x) := by
      rw [len_smul, abs_of_pos ht]
      exact (div_le_iff₀ (len_pos.mpr hx)).mp he
    simp [reg, g1_far h, K_smul _ ht, mul_inv_cancel_left₀ ht.ne']

/-- ∆K is a Dirac with the charge from `g1`; pass from scaled copies of
`g1` by two dominated convergence arguments. -/
theorem fundamental [CompleteSpace E] (hf : Test f) :
    ∫ x, K x • lap f x = charge • f 0 := by
  refine tendsto_nhds_unique (reg_limit hf.lap) ?_
  rw [charge, ← integral_smul_const]
  have e : (fun t => ∫ x, reg t x • lap f x) =ᶠ[atTop]
      (fun t => ∫ x, lap g1 x • f (t⁻¹ • x)) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ibp_lap (smooth_reg t) hf, integral_dilate _ (inv_pos.mpr ht)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [reg, lap_smul, lap_dilate, smul_inv_smul₀ ht.ne']
    · rw [smul_smul]
      simp only [smul_eq_mul]
      congr 1
      field_simp
    · apply cAt₂
      exact mass_profile_contDiff.comp (by fun_prop)
  apply Tendsto.congr' e.symm
  obtain ⟨B, hB⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (lap_g1_integrable.norm.mul_const B) ?_
  · exact Eventually.of_forall fun t =>
      ((smooth_lap mass_profile_contDiff).continuous.smul
        (hf.smooth.continuous.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with x
    rw [norm_smul]
    gcongr
    apply hB
  · filter_upwards with x
    refine tendsto_const_nhds.smul (hf.smooth.continuous.continuousAt.tendsto.comp ?_)
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := x))

end

section
variable {f : X 3 → E}

def Kmul (f : X 3 → E) (x : X 3) : E := ∫ y, K y • f (x-y)

open ContinuousLinearMap (lsmul)

theorem smooth_Kmul (hf : Test f) :
    ContDiff ℝ ∞ (Kmul f) :=
  hf.compact.contDiff_convolution_right (lsmul ℝ ℝ) kernel_loc hf.smooth

theorem pd_Kmul (hf : Test f) (i) :
    pd i (Kmul f) = Kmul (pd i f) := by
  funext x
  refine (pd_of i (hf.compact.hasFDerivAt_convolution_right (lsmul ℝ ℝ) kernel_loc
    (hf.smooth.of_le (by simp)) x)).trans ?_
  exact convolution_precompR_apply _ kernel_loc (hf.compact.fderiv ℝ)
    (hf.smooth.continuous_fderiv (by simp)) _ _

theorem integ_Kmul (hf : Test f) (x) :
    Integrable (fun y => K y • f (x-y)) :=
  hf.compact.convolutionExists_right (lsmul ℝ ℝ) kernel_loc hf.smooth.continuous x

theorem Kmul_swap (f : X 3 → E) (x) : Kmul f x = ∫ y, K (x-y) • f y :=
  convolution_eq_swap (f := K) (g := f) (lsmul ℝ ℝ)

theorem integ_Kmul_swap (hf : Test f) (x) :
    Integrable (fun y => K (x-y) • f y) :=
  (hf.compact.convolutionExists_right (lsmul ℝ ℝ) kernel_loc hf.smooth.continuous x).integrable_swap
private theorem pd_flip (hf : ContDiff ℝ ∞ f) (i) (x : X 3) :
    pd i (fun y => f (x-y)) = fun y => -pd i f (x-y) := by
  funext y
  rw [pd_chain i (hf.differentiable (by simp) _) (by fun_prop),
    pd_sub i (by fun_prop) (by fun_prop), pd_id, pd_const, zero_sub, map_neg]
  rfl
theorem lap_Kmul [CompleteSpace E] (hf : Test f) (x) :
    lap (Kmul f) x = charge • f x := by
  have h := fundamental (f := fun y => f (x-y))
    ⟨hf.1.comp (by fun_prop), hf.2.comp_homeomorph (Homeomorph.subLeft x)⟩
  rw [sub_zero] at h
  rw [← h]
  unfold lap
  have e (i) (y : X 3) :
      pd i (pd i (fun y => f (x-y))) y = pd i (pd i f) (x-y) := by
    rw [pd_flip hf.1, pd_neg, pd_flip (hf.pd i).1, neg_neg]
  simp_rw [e, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_Kmul hf, pd_Kmul (hf.pd i)]
    rfl
  · exact fun i _ => integ_Kmul ((hf.pd i).pd i) _

end

inductive Decay
  | strong
  | weak

namespace Decay

def d : Decay → ℝ
  | .strong => -3/2
  | .weak => -1/2

def tag : Decay → ℝ
  | .strong => 1
  | .weak => 0

variable (q : Decay)

def momentTest (f : X 3 → E) : E := q.tag • charge⁻¹ • ∫ x, f x

def potTest (f : X 3 → E) : X 3 → E :=
  charge⁻¹ • Kmul f - fun x => g1 x • q.momentTest f

theorem smooth_potTest {f : X 3 → E} (hf : Test f) :
    ContDiff ℝ ∞ (q.potTest f) :=
  ((smooth_Kmul hf).const_smul _).sub (mass_profile_contDiff.smul contDiff_const)

theorem lap_potTest [CompleteSpace E] {f : X 3 → E}
    (hf : Test f) (x) :
    lap (q.potTest f) x = f x - lap g1 x • q.momentTest f := by
  have h := smooth_Kmul hf
  rw [potTest, lap_sub, lap_smul (cAt₂ h), lap_smul_const (cAt₂ mass_profile_contDiff),
    lap_Kmul hf, inv_smul_smul₀ charge_neg.ne]
  · exact cAt₂ (h.const_smul _)
  · exact cAt₂ (mass_profile_contDiff.smul contDiff_const)

def kr (r : ℝ) (y z : X 3) : ℝ :=
  K (y - z) - q.tag * (r * g1 (r • y))

theorem potTest_formula {f : X 3 → E} (hf : Test f)
    {r : ℝ} (hr : 0 < r) (y) :
    q.potTest f (r • y) =
      charge⁻¹ • ∫ z, (r^2 * q.kr r y z) • f (r • z) := by
  have e (x) : q.potTest f x =
      charge⁻¹ • ∫ z, (K (x-z) - q.tag * g1 x) • f z := by
    simp_rw [sub_smul]
    have hi : Integrable (fun z => (q.tag * g1 x) • f z) := hf.int.smul _
    rw [integral_sub (integ_Kmul_swap hf x) hi, integral_smul (q.tag * g1 x) f]
    simp only [potTest, Pi.sub_apply, Pi.smul_apply, momentTest, Kmul_swap, smul_sub, smul_smul]
    congr 2
    ac_rfl
  rw [e, integral_dilate _ hr]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← smul_sub, K_smul _ hr, smul_smul, kr]
  congr 1
  field_simp

end Decay

/-! ## Point-value estimates

Source `f` of weight d−2 with envelope p. In the integral for
`potTest f (r • y)` with r the radius at zone i and y local, use:

* `point_envelope`: estimate `f (r • z)` by `p i` and powers of
  `‖z‖ + r⁻¹`, losing only a quarter power for envelope transfer.
* `kr_strong`: effective kernel (after moment correction at strong
  weight) gains a power near z = 0, by taking a difference.
* `profile_bound`, `point_dom`: combined, after factoring `p i` and
  expected powers of r, these give an integrable majorant, sum of
  translates at 0 and y of a profile |z|^(-11/4) near zero, |z|^(-13/4)
  at infinity. The dominance tactics handle all relative scales at once.
-/
theorem int_dom {f : ℋ (X 3 → E)} {a : ℋ ℝ}
    (p : ℋ (X 3 → Prop)) (g : ℋ (X 3 → ℝ))
    (hp : Ev (∀ᵐ z ∂volume, p z))
    (hg : Ev (Integrable g ∧ ∀ z, 0 ≤ g z))
    (hg' : ordinary.Dom (∫ z, g z) 1)
    (h : ∀ z : ℋ (X 3), Ev (p z) → ordinary.Dom (f z) (a * g z)) :
    ordinary.Dom (∫ z, f z) a := by
  obtain ⟨c, hc, hb⟩ := Dom.uniform (p := p) (x := f) (a := fun z => a * g z) h
  have hi : Ev (‖∫ z, f z‖ ≤ c * |a| * ∫ z, g z) := by
    evt [hp, hg, hb]
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hg.1.const_mul _)
    filter_upwards [hp] with z hz
    simpa only [abs_mul, abs_of_nonneg (hg.2 z), ← mul_assoc] using hb.2 z hz
  dominance only [hi, hc, hg']

theorem len_nn (z : ℋ (X 3)) : Ev (0 ≤ len z) := Ev.all fun [_] => len_nonneg _

theorem dom_len (z : ℋ (X 3)) : ordinary.Dom z (len z) :=
  Dom.of_le (Ev.all fun [_] => (norm_le_len _).trans (le_abs_self _))

theorem len_dom (z : ℋ (X 3)) : ordinary.Dom (len z) ‖z‖ := by
  have h : Ev (len z ≤ √(Fintype.card (Fin 3)) * ‖z‖) := Ev.all fun [_] => len_le _
  dominance only [h, len_nn z]

theorem Decay.momentTest_dom [FiniteDimensional ℝ E]
    {f : ℋ (X 3 → E)} {a : ℋ ℝ} {j : ℕ} {q : Decay}
    (hj : 6 ≤ j) (hf : WDom .l2 j (q.d - 2) f a) :
    ordinary.Dom (q.momentTest f) a := by
  cases q with
  | weak =>
    simp only [momentTest, tag, zero_smul]
    exact Dom.zero
  | strong =>
    suffices hh : ordinary.Dom (∫ z, f z) a by
      unfold momentTest
      dominance only [hh]
    refine int_dom (fun _ => True) (fun z => (1 + ‖z‖) ^ (-(7/2) : ℝ))
      (Ev.all fun [_] => by simp)
      (Ev.all fun [_] => ⟨integrable_one_add_norm (by norm_num [dim3]), fun _ => by positivity⟩)
      (by dominance only) ?_
    intro z _
    have h := hf.weval hj z
    simp only [d] at h
    dominance only [h, dom_len z]

private def profile (z : X 3) :=
  (1 + ‖z‖) ^ (-(13/4) : ℝ) +
  (1 + ‖z‖) ^ (-(13/4) : ℝ) * ‖z‖ ^ (-(11/4) : ℝ)

private theorem profile_nonneg (z) : 0 ≤ profile z := by
  unfold profile
  positivity

private theorem profile_integ : Integrable profile := by
  have hi : Integrable (fun z : X 3 => (1 + ‖z‖) ^ (-(13/4) : ℝ)) :=
    integrable_one_add_norm (by norm_num [dim3])
  unfold profile
  refine Integrable.add hi ?_
  have hm : Measurable (fun z : X 3 =>
      (1 + ‖z‖) ^ (-(13/4) : ℝ) * ‖z‖ ^ (-(11/4) : ℝ)) := by fun_prop
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball 0 1)]
  apply IntegrableOn.union
  · refine integrableOn_ball_of_norm_le_rpow (α := 11/4) (C := 1) (by simp)
      (by norm_num [dim3]) ?_ hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
  · refine hi.restrict.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hz) (by norm_num)

private theorem profile_bound {r : ℋ ℝ} (hr : Ev (0 < r))
    {y z : ℋ (X 3)}
    (hy' : ordinary.Dom (1 : ℋ ℝ) (‖y‖ + r⁻¹))
    (hz : Ev (z ≠ 0)) :
    ordinary.Dom
      ((‖z‖ + r⁻¹) ^ (-5/2 : ℝ) * stretch (‖z‖ + r⁻¹) / ‖y-z‖)
      (profile z + profile (y-z)) := by
  unfold profile stretch
  dominance only [hr, hy', hz]

theorem len_far_ev {z : ℋ (X 3)} (h : ¬ ordinary.Dom z 1) : Ev (2 < len z) := by
  dominance only [h, dom_len z, len_nn z]

private theorem kr_strong {r : ℋ ℝ} (hr : Ev (0 < r))
    {y z : ℋ (X 3)} (hy : ordinary.Dom (1 : ℋ ℝ) (‖y‖ + r⁻¹))
    (hne : Ev (y - z ≠ 0)) :
    ordinary.Dom (Decay.strong.kr r y z) ((‖z‖ + r⁻¹) / ‖y-z‖) := by
  by_cases h : ordinary.Dom (r • y) 1
  · obtain ⟨x, hx⟩ := h.exists_cv
    have hb := (hx.post mass_profile_contDiff.continuous.continuousAt).dom
    simp only [Decay.kr, K, Decay.tag]
    dominance only [hb, h, hy, hr, hne, dom_len (y-z)]
  have he : Ev (Decay.strong.kr r y z =
      (len y - len (y-z)) / (len y * len (y-z))) := by
    evt [hr, hne, len_far_ev h] with hr hne hl
    have yp : 0 < len y := len_pos.mpr (by intro e; norm_num [e] at hl)
    rw [Decay.kr, Decay.tag, one_mul, g1_far hl.le, K_smul y hr, mul_inv_cancel_left₀ hr.ne',
      K, K]
    have := len_pos.mpr hne
    field_simp
  have hd : Ev (|len y - len (y-z)| ≤ len z) := Ev.all (fun [_] => by
    simpa using abs_len_sub_len_le y (y-z))
  dominance only [hr, hy, he, hne, hd, h, dom_len y, dom_len (y-z), len_dom z]

theorem Rpos (i : ℋ ℕ) : Ev (0 < radius i) := Ev.all (radius_pos _)
theorem Rge (i : ℋ ℕ) : Ev (1 ≤ radius i) := Ev.all (radius_ge _)

theorem point_envelope [FiniteDimensional ℝ E]
    {m : Mode} {j : ℕ} {q : Decay} {f : ℋ (X 3 → E)} {a : ℋ ℝ}
    (hj : 6 ≤ j) (hf : WDom m j (q.d - 2) f a) :
    ∃ p : ℋ (ℕ → ℝ), Env m p a ∧
      ∀ (i : ℋ ℕ) (z : ℋ (X 3)), ordinary.Dom (f (radius i • z))
        (p i * radius i ^ (q.d - 2) *
          ((‖z‖ + (radius i)⁻¹) ^ (q.d - 2) * stretch (‖z‖ + (radius i)⁻¹))) := by
  obtain ⟨p, hp, hs, h⟩ := hf.charts
  refine ⟨p, hp, fun i z => ?_⟩
  obtain ⟨k, x, hx, hz⟩ := exists_chart (radius i • z)
  apply ((h k x (goodPt_zone (hx.mono fun [_] hx => subset_closure hx))).eval hz (by omega)).congr
    (Ev.all (fun [_] => congrArg f (smul_inv_smul₀ (radius_pos k).ne' _))) |>.trans
  have ht : Ev (p k ≤ stretch (radius k / radius i) * p i) := hs.mono fun [_] hs => hs k i
  have hn : Ev (0 ≤ p k) := hp.nn.mono fun [_] t => t k
  unfold stretch at ht ⊢
  cases q <;> simp only [Decay.d] <;>
    dominance only [ht, hn, Rpos i, Rpos k, Rge k, hz.dom]

private theorem point_dom {q : Decay} {p r : ℋ ℝ} (hr : Ev (0 < r))
    {y z : ℋ (X 3)} (hy : ordinary.Dom (1 : ℋ ℝ) (‖y‖ + r⁻¹))
    (hne : Ev (y - z ≠ 0)) (hz : Ev (z ≠ 0))
    {v : ℋ E} (hv : ordinary.Dom v
      (p * r ^ (q.d - 2) * ((‖z‖ + r⁻¹) ^ (q.d - 2) * stretch (‖z‖ + r⁻¹)))) :
    ordinary.Dom ((r^2 * q.kr r y z) • v)
      (p * r ^ q.d * (profile z + profile (y-z))) := by
  have hp := profile_bound hr hy hz
  cases q with
  | weak =>
    simp only [Decay.d, Decay.kr, Decay.tag, zero_mul, sub_zero, K] at hv ⊢
    dominance only [hv, hp, hr, dom_len (y-z), hne]
  | strong =>
    simp only [Decay.d] at hv ⊢
    dominance only [hv, hp, hr, kr_strong hr hy hne]

theorem GoodPt.lower {x : X 3} {r : ℋ ℝ} (hx : GoodPt r x) (hr : Ev (0 < r))
    {y : ℋ (X 3)} (hy : Cv y x) :
    ordinary.Dom (1 : ℋ ℝ) (‖y‖ + r⁻¹) := by
  cases hx with
  | inl h =>
    dominance only [hr, Cv.lower_dom (hy.post continuous_norm.continuousAt) (norm_ne_zero_iff.mpr h)]
  | inr h =>
    dominance only [hr, h]

def PWDom (m : Mode) (δ : ℝ) (f : ℋ (X 3 → E)) (a : ℋ ℝ) :=
  ∃ p : ℋ (ℕ → ℝ), Env m p a ∧
    ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
      ∀ y : ℋ (X 3), Cv y x → ordinary.Dom (f (radius i • y)) (p i * radius i ^ δ)

theorem Decay.potTest_pwDom [FiniteDimensional ℝ E]
    {m : Mode} {j : ℕ} {q : Decay} {f : ℋ (X 3 → E)} {a : ℋ ℝ}
    (hj : 6 ≤ j) (hf : WDom m j (q.d - 2) f a)
    (hs : Ev (Test f)) :
    PWDom m q.d (q.potTest f) a := by
  obtain ⟨p, hp, h⟩ := point_envelope hj hf
  refine ⟨p, hp, fun i x hx y hy => ?_⟩
  refine Dom.congr ?_ (hs.mono fun [_] hs =>
    (q.potTest_formula hs (radius_pos i) y).symm)
  have ht : ordinary.Dom
      (∫ z, (radius i^2 * q.kr (radius i) y z) • f (radius i • z))
      (p i * radius i ^ q.d) := by
    refine int_dom (fun z => y - z ≠ 0 ∧ z ≠ 0) (fun z => profile z + profile (y-z)) ?_ ?_ ?_ ?_
    · apply Ev.all
      intro
      filter_upwards [ae_ne y, ae_ne 0] with z hz h0
      exact ⟨sub_ne_zero.mpr (Ne.symm hz), h0⟩
    · exact Ev.all ⟨profile_integ.add (profile_integ.comp_sub_left _),
        fun _ => add_nonneg (profile_nonneg _) (profile_nonneg _)⟩
    · simp_rw [integral_add profile_integ (profile_integ.comp_sub_left _), integral_sub_left_eq_self]
      dominance only
    · intro z hz
      obtain ⟨hne, h0⟩ := Ev.and_iff.mp hz
      exact point_dom (Rpos i) (hx.lower (Rpos i) hy) hne h0 (h i z)
  dominance only [ht]

/-! ## Elliptic regularity transfer -/

end AFWeight

variable [FiniteDimensional ℝ E] {m : Mode} {δ : ℝ} {j k : ℕ}
  {f : ℋ (X 3 → E)} {a : ℋ ℝ} {x : X 3}

theorem AFWeight.Env.add {p q : ℋ (ℕ → ℝ)}
    (hp : Env m p a) (hq : Env m q a) : Env m (fun i => p i + q i) a := by
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, hB, hq⟩ := hq
  refine ⟨A+B, by positivity, ?_⟩
  evt [hp, hq]
  rw [add_mul]
  exact hp.add hq

theorem wdom_of_lap
    (hc : Ev (∀ y, CAt 2 f y))
    (hl : WDom m j (δ - 2) (lap f) a)
    (hp : PWDom m δ f a) :
    WDom m (j+2) δ f a := by
  obtain ⟨p, hp, hp'⟩ := hp
  obtain ⟨q, hq, -, hq'⟩ := hl.charts
  apply WDom.of_charts (hp.add hq)
  intro i x hx
  have hp0 : Ev (0 ≤ p i) := hp.nn.mono fun [_] h => h i
  have hq0 : Ev (0 ≤ q i) := hq.nn.mono fun [_] h => h i
  refine ldom_of_lap ?_ ?_ (fun y hy =>
    (hp' i x hx y hy).trans (by dominance only [hp0, hq0]))
  · evt [hc]
    intro y
    exact ContDiffAt.comp y (hc _) (by fun_prop)
  · have h := (hq' i x hx).smul (c := radius i ^ 2) Dom.refl
    refine (h.trans ?_).congr (Ev.all (funext fun _ => (lap_dilate ..).symm))
    dominance only [hp0, hq0, Rpos i]

theorem RDom.to_pwDom (hf : WDom m j δ f a) (hj : 6 ≤ j) : PWDom m δ f a := by
  obtain ⟨p, hp, -, h⟩ := hf.charts
  exact ⟨p, hp, fun i x hx _ hy => (h i x hx).eval hy (by omega)⟩

theorem AFWeight.space_cAt {f : X 3 → E} (hf : (space m j δ E).Has f)
    (hk : 3 + 2*k < 2*j) (x) : CAt k f x :=
  Ev.const_iff.mp ((LDom.const (space_hAt hf x)).cAt cv_const hk)

theorem RDom.wC (hf : WDom m j δ f a)
    (hk : 3 + 2*k < 2*j) : Ev (∀ y, CAt k f y) :=
  hf.has.mono fun [_] h => space_cAt h hk

theorem RDom.wboot (hf : WDom m k δ f a) (hk : 6 ≤ k)
    (hl : WDom m j (δ - 2) (lap f) a) :
    WDom m (j+2) δ f a :=
  wdom_of_lap (hf.wC (k := 2) (by omega)) hl (hf.to_pwDom hk)

namespace AFWeight

theorem lap_g1_column {v : ℋ E} (hj : 12 ≤ j) (hv : ordinary.Dom v a) :
    WDom m j δ (fun x => lap g1 x • v) a := by
  have h : WDom m j δ (lap g1) 1 :=
    RDom.const (smooth_has compact_lap_g1 (smooth_lap mass_profile_contDiff))
  simpa only [add_zero, one_mul] using!
    h.wbil (RDom.wconst hv _) hj (ContinuousLinearMap.lsmul ℝ ℝ)

theorem Decay.potTest_dom {q : Decay} (hj : 12 ≤ j)
    (hf : WDom .l2 j (q.d - 2) f a)
    (hs : Ev (Test f)) :
    WDom .l2 (j+2) q.d (q.potTest f) a := by
  have hk : 6 ≤ j := by omega
  refine wdom_of_lap ?_ ?_ (potTest_pwDom hk hf hs)
  · evt [hs]
    exact fun _ => cAt₂ (q.smooth_potTest hs)
  · apply (hf.sub (lap_g1_column hj (momentTest_dom hk hf))).congr
    evt [hs]
    exact funext fun x => (q.lap_potTest hs x).symm

end AFWeight

/-! ## Bounded linear operators on raw spaces -/

namespace RawSpace

section
variable (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]

def flat : RawSpace G where
  Has _ := True
  size := norm
  zero := trivial
  add _ _ := trivial
  smul _ _ _ := trivial
  nonneg _ := norm_nonneg _
  add_le _ _ := norm_add_le _ _
  size_smul _ _ _ := norm_smul _ _

instance : (flat G).Sep := ⟨fun _ h => norm_eq_zero.mp h⟩

instance [CompleteSpace G] : (flat G).Complete where
  limit {x} _ h := by
    have hc : CauchySeq x := Metric.cauchySeq_iff.mpr (by simp_rw [dist_eq_norm_sub]; exact h)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y, trivial, tendsto_iff_norm_sub_tendsto_zero.mp hy⟩

theorem flat_dom {v : ℋ G} : RDom (flat G) v a ↔ ordinary.Dom v a :=
  ⟨fun h => by have hd : ordinary.Dom ‖v‖ a := h.dom; dominance only [hd],
   fun h => ⟨Ev.all trivial, h.norm⟩⟩

end

variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  (S : RawSpace A) (T : RawSpace B)

/-- Any algebraic projection onto membership, the identity for members. -/
def retract : A →ₗ[ℝ] S.El :=
  (S.valLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.injective)).choose

theorem retract_val (v : S.El) : S.retract v.val = v :=
  DFunLike.congr_fun
    (S.valLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.injective)).choose_spec v
def lowerMap (L : S.El →L[ℝ] T.El) : A →ₗ[ℝ] B :=
  T.valLinear.comp (L.toLinearMap.comp S.retract)

theorem lowerMap_val (L : S.El →L[ℝ] T.El) (v : S.El) :
    S.lowerMap T L v.val = (L v).val :=
  congrArg (fun t => (L t).val) (S.retract_val v)

def Bounded (f : A → B) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ v, S.Has v → T.Bd (C * S.size v) (f v)

theorem bounded_of_dom {f : A → B}
    (h : ∀ (a : ℋ ℝ) (v : ℋ A), RDom S v a → RDom T (f v) a) :
    S.Bounded T f :=
  RDom.uniform_std (fun _ => T) f S.size S.Has (fun _ => S.nonneg)
    fun _ hv => h _ _ (.self hv)

theorem bounded_lowerMap (L : S.El →L[ℝ] T.El) : S.Bounded T (S.lowerMap T L) := by
  refine ⟨‖L‖ + 1, by positivity, fun v hv => ?_⟩
  let x : S.El := ⟨v, hv⟩
  change T.Bd (_ * ‖x‖) (S.lowerMap T L x.val)
  rw [lowerMap_val]
  exact ⟨(L x).has, (L.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))⟩

/-- Bounded and linear on members. -/
structure BLinear (f : A → B) : Prop where
  bounded : S.Bounded T f
  add {x y} : S.Has x → S.Has y → f (x + y) = f x + f y
  smul (r : ℝ) {x} : S.Has x → f (r • x) = r • f x

variable {S T} {f : A → B}

theorem Bounded.has (hf : S.Bounded T f) {v} (hv : S.Has v) : T.Has (f v) :=
  (hf.choose_spec.2 _ hv).has

theorem Bounded.dom (hf : S.Bounded T f) {v : ℋ A} (hv : RDom S v a) :
    RDom T (f v) a :=
  hv.map_const (Ev.all (hf.choose_spec.2 v))

theorem Bounded.tiny (hf : S.Bounded T f) {v : ℋ A} (hv : RTiny S v) :
    RTiny T (f v) :=
  hv.lift fun _ _ => hf.dom

theorem Bounded.linear {f : A →ₗ[ℝ] B} (hf : S.Bounded T f) : S.BLinear T f :=
  ⟨hf, fun _ _ => map_add .., fun _ _ _ => map_smul ..⟩

def BLinear.clm (hf : S.BLinear T f) : S.El →L[ℝ] T.El :=
  let L : S.El →ₗ[ℝ] T.El :=
    { toFun := fun x => ⟨f x.val, hf.bounded.has x.has⟩
      map_add' := fun x y => T.injective (hf.add x.has y.has)
      map_smul' := fun r x => T.injective (hf.smul r x.has) }
  L.mkContinuous hf.bounded.choose fun x => (hf.bounded.choose_spec.2 _ x.has).le

theorem BLinear.clm_val (hf : S.BLinear T f) (x : S.El) :
    (hf.clm x).val = f x.val := rfl

def BLinear.lin (hf : S.BLinear T f) : A →ₗ[ℝ] B :=
  S.lowerMap T hf.clm

theorem BLinear.lin_eq (hf : S.BLinear T f) {x} (hx : S.Has x) : hf.lin x = f x :=
  S.lowerMap_val T hf.clm ⟨x, hx⟩

theorem BLinear.lin_bound (hf : S.BLinear T f) : S.Bounded T hf.lin :=
  S.bounded_lowerMap T _

/-- Restrict to a submodule of raw inputs. -/
def on (S : RawSpace A) (D : Submodule ℝ A) : RawSpace A where
  Has x := S.Has x ∧ x ∈ D
  size := S.size
  zero := ⟨S.zero, D.zero_mem⟩
  add hx hy := ⟨S.add hx.1 hy.1, D.add_mem hx.2 hy.2⟩
  smul r _ hx := ⟨S.smul r hx.1, D.smul_mem r hx.2⟩
  nonneg hx := S.nonneg hx.1
  add_le hx hy := S.add_le hx.1 hy.1
  size_smul r _ hx := S.size_smul r hx.1

theorem BLinear.extend [T.Sep] [T.Complete] {D : Submodule ℝ A}
    (hf : (S.on D).BLinear T f)
    (hd : ∀ x, S.Has x → ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, S.Bd ε (y-x)) :
    ∃ L : A →ₗ[ℝ] B, S.Bounded T L ∧ ∀ x, S.Has x → x ∈ D → L x = f x := by
  let i : (S.on D).El →ₗᵢ[ℝ] S.El :=
    { toFun := fun v => ⟨v.val, v.has.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  have hi : DenseRange i := by
    intro x
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨y, hy, h⟩ := hd x.val x.has (ε/2) (half_pos hε)
    have hym := S.add h.has x.has
    rw [sub_add_cancel] at hym
    let z : (S.on D).El := ⟨y, hym, hy⟩
    refine ⟨i z, mem_range_self _, ?_⟩
    rw [dist_comm, S.dist_eq]
    exact h.le.trans_lt (half_lt_self hε)
  let L := hf.clm.extend i.toContinuousLinearMap
  refine ⟨S.lowerMap T L, S.bounded_lowerMap T _, fun x hx hD => ?_⟩
  let y : (S.on D).El := ⟨x, hx, hD⟩
  have he : L (i y) = hf.clm y :=
    hf.clm.extend_eq (e := i.toContinuousLinearMap) hi i.isometry.isUniformInducing y
  exact (S.lowerMap_val T L (i y)).trans (congrArg El.val he)

end RawSpace

theorem RDom.wlap (hf : WDom m (j+2) δ f a) (hj : 8 ≤ j) :
    WDom m j (δ - 2) (lap f) a := by
  refine (RDom.sum (f := fun i => pd i (pd i f)) Finset.univ ?_).congr
    (Ev.all (fun [_] => funext fun x => by simp [lap]))
  intro i _
  simpa only [show j + 2 - 1 - 1 = j by omega, show δ - 1 - 1 = δ - 2 by ring] using
    (hf.wpder (by omega) i).wpder (by omega) i

theorem RTiny.eq_zero {A : Type} [AddCommGroup A] [Module ℝ A]
    {S : RawSpace A} [S.Sep] {x : A} (hx : RTiny S x) : x = 0 :=
  RawSpace.Sep.eq_zero (Ev.const_iff.mp hx.has) (tendsto_nhds_unique cv_const hx.cv)

/-! ## Extension of the potential -/

namespace AFWeight
theorem approx_cur {f : X 3 → E} (hj : 12 ≤ j) (hf : (space .l2 j δ E).Has f) :
    ∃ g : ℋ (X 3 → E), Ev (g ∈ tests E) ∧ WTiny j δ (g - f) := by
  obtain ⟨a, ha, hp⟩ := exists_pos_cv_zero
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp (hp.mono fun [_] h => approx hj hf h)
  exact ⟨g, hg.mono (fun [_] h => ⟨h.1, h.2.1⟩),
    (RDom.of_bd (hg.mono fun [_] h => h.2.2)).tiny ha⟩

namespace Decay

variable (q : Decay)

private theorem test_linear :
    ((space .l2 12 (q.d - 2) E).on (tests E)).BLinear
      ((RawSpace.flat E).prod (space .l2 14 q.d E)) (fun f => (q.momentTest f, q.potTest f)) := by
  constructor
  · refine RawSpace.bounded_of_dom _ _ fun a f h => ?_
    have hf : WDom .l2 12 (q.d - 2) f a :=
      ⟨h.has.mono (fun [_] h => h.1), h.dom⟩
    exact ((RawSpace.flat_dom _).mpr (momentTest_dom (by decide) hf)).prod
      (potTest_dom le_rfl hf (h.has.mono fun [_] h => h.2))
  · rintro f g ⟨-, hf⟩ ⟨-, hg⟩
    change Test f at hf
    change Test g at hg
    have he : q.momentTest (f + g) = q.momentTest f + q.momentTest g := by
      simp only [momentTest, Pi.add_apply, integral_add hf.int hg.int, smul_add]
    refine Prod.ext he (show q.potTest (f + g) = q.potTest f + q.potTest g from ?_)
    funext x
    simp only [potTest, Kmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, he, smul_add,
      integral_add (integ_Kmul hf _) (integ_Kmul hg _)]
    abel
  · intro r f _
    have he : q.momentTest (r • f) = r • q.momentTest f := by
      simp only [momentTest, Pi.smul_apply, integral_smul]
      rw [smul_comm charge⁻¹ r, smul_comm q.tag r]
    refine Prod.ext he (show q.potTest (r • f) = r • q.potTest f from ?_)
    funext x
    simp only [potTest, Kmul, Pi.smul_apply, Pi.sub_apply, he]
    simp_rw [smul_comm (K _) r, integral_smul]
    rw [smul_sub, smul_comm charge⁻¹ r, smul_comm (g1 _) r]

theorem exists_extension :
    ∃ L : (X 3 → E) →ₗ[ℝ] E × (X 3 → E),
      (space .l2 12 (q.d - 2) E).Bounded ((RawSpace.flat E).prod (space .l2 14 q.d E)) L ∧
      ∀ f ∈ tests E, L f = (q.momentTest f, q.potTest f) := by
  have : (space .l2 14 q.d E).Complete := complete (by decide)
  obtain ⟨L, hb, he⟩ := (q.test_linear (E := E)).extend (by
    intro f hf ε hε
    obtain ⟨g, hg, hs, h⟩ := approx le_rfl hf hε
    exact ⟨g, ⟨hg, hs⟩, h⟩)
  exact ⟨L, hb, fun f hf => he _ (Test.has hf) hf⟩

/-- Normalized mean (strong), zero (weak). The extra tag makes the
latter exact even outside the space. -/
def moment : (X 3 → E) →ₗ[ℝ] E :=
  q.tag • ((LinearMap.fst ℝ _ _).comp q.exists_extension.choose)

/-- Potential operator. -/
def pot : (X 3 → E) →ₗ[ℝ] (X 3 → E) :=
  (LinearMap.snd ℝ _ _).comp q.exists_extension.choose

theorem weak_moment (f : X 3 → E) : weak.moment f = 0 := by
  simp [moment, tag]

theorem moment_dom (hf : WDom .l2 12 (q.d - 2) f a) : ordinary.Dom (q.moment f) a := by
  have h := (RawSpace.flat_dom _).mp (q.exists_extension.choose_spec.1.dom hf).fst
  change ordinary.Dom (q.tag • (q.exists_extension.choose f).1) a
  dominance only [h]

theorem pot_low (hf : WDom .l2 12 (q.d - 2) f a) : WDom .l2 14 q.d (q.pot f) a :=
  (q.exists_extension.choose_spec.1.dom hf).snd

theorem pot_cAt {f : X 3 → E} (hf : (space .l2 12 (q.d - 2) E).Has f) (x) :
    CAt 2 (q.pot f) x :=
  space_cAt (k := 2) (q.pot_low (RDom.const hf)).has_std (by decide) _

theorem moment_test {g : X 3 → E} (hg : Test g) : q.moment g = q.momentTest g := by
  change q.tag • (q.exists_extension.choose g).1 = _
  rw [q.exists_extension.choose_spec.2 g hg]
  cases q <;> simp [momentTest, tag]

theorem pot_test {g : X 3 → E} (hg : Test g) : q.pot g = q.potTest g :=
  congrArg Prod.snd (q.exists_extension.choose_spec.2 g hg)

theorem weak_pot_test {g : X 3 → E} (hg : Test g) :
    weak.pot g = strong.pot g + fun x => g1 x • strong.moment g := by
  rw [pot_test _ hg, pot_test _ hg, moment_test _ hg]
  funext x
  simp [potTest, momentTest, tag]

private theorem lap_test {g : X 3 → E} (hg : Test g) (x) :
    lap (q.pot g) x = g x - lap g1 x • q.moment g := by
  rw [pot_test _ hg, moment_test _ hg, lap_potTest _ hg]

/-- The finite-rank error is smooth compactly supported. -/
theorem lap_pot {f : X 3 → E} (hf : (space .l2 12 (q.d - 2) E).Has f) :
    lap (q.pot f) = f - fun x => lap g1 x • q.moment f := by
  obtain ⟨g, hg, ht⟩ := approx_cur le_rfl hf
  obtain ⟨a, ha, h⟩ := ht.symm.rate
  apply sub_eq_zero.mp
  refine RTiny.eq_zero ((((q.pot_low h).wlap (j := 12) (by decide)).sub
    (h.sub (lap_g1_column le_rfl (q.moment_dom h)))).tiny ha |>.congr ?_)
  evt [hg]
  funext x
  simp only [map_sub, Pi.sub_apply]
  rw [lap_sub (q.pot_cAt hf _) (q.pot_cAt (Test.has hg) _), q.lap_test hg,
    smul_sub]
  abel

theorem pot_dom (hj : 12 ≤ j) (hf : WDom .l2 j (q.d - 2) f a) :
    WDom .l2 (j+2) q.d (q.pot f) a := by
  have h := hf.wmono hj le_rfl
  refine (q.pot_low h).wboot (by decide) ?_
  exact (hf.sub (lap_g1_column hj (q.moment_dom h))).congr
    (h.has.mono fun [_] hh => (q.lap_pot hh).symm)

theorem pot_local (hj : 12 ≤ j) (hf : WDom .l2 12 (q.d - 2) f a)
    (hl : LDom j f x a) : LDom (j+2) (q.pot f) x a := by
  have h := q.pot_low hf
  refine ldom_of_lap (h.wC (k := 2) (by decide)) ?_ (fun _ hy =>
    (h.wloc x).eval hy (by decide))
  exact (hl.sub ((lap_g1_column (m := .sup) (δ := 0) hj (q.moment_dom hf)).wloc x)).congr
    (hf.has.mono fun [_] hh => (q.lap_pot hh).symm)

end Decay
end AFWeight

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
