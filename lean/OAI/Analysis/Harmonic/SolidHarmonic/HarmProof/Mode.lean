module

public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Calculus.Gevrey.Calculus
public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds
import OAI.Analysis.VectorCalculus.RayIntegrals

/-! # Homogeneous modes: ball and shell

We use `Region` to hold the choice. On the ball, the fields we test
against are homogeneous of nonnegative degrees and we look at shrinking
dilations; on the shell, they have degree ≤ -3 and we use expanding
dilations.

* Common setup (`Harmonic.SolidHarmonic.HarmProof.Region`): support, degree, pairing,
  faithfulness of modes.
* Radial identities, used also to control exterior tails.
* Filling the exterior modes across the inner ball.

-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace

open scoped NormEstimates.FastNormed FastVector SolidHarmonic.FastRealJet

@[expose] public section

/-! ## The test modes -/

namespace SolidHarmonic.HarmProof
open VJet

inductive Region
| ball
| shell

namespace Region

def T : Region → Set ℝ
  | ball => Ioc 0 1
  | shell => Ici 1

def deg : Region → ℕ → ℤ
  | ball, i => i
  | shell, i => -((i + 3 : ℕ) : ℤ)

variable (r : Region)

theorem one_T : 1 ∈ r.T := by cases r <;> simp [T]

theorem convex_T : Convex ℝ r.T := by
  cases r
  · exact convex_Ioc _ _
  · exact convex_Ici _

theorem pos {t : ℝ} (h : t ∈ r.T) : 0 < t := by
  cases r
  · exact h.1
  · exact zero_lt_one.trans_le h

theorem deg_injective : Function.Injective r.deg := by
  cases r <;> intro i j <;> simp [deg]

def weight : Region → R3 → ℝ
  | ball => ballWeight
  | shell => shellWeight

theorem weight_nonneg (x) : 0 ≤ r.weight x := by
  cases r <;> exact Real.smoothTransition.nonneg _

theorem radial : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ r.weight = fun x => u (‖x‖ ^ 2) := by
  cases r
  · exact ⟨fun t => Real.smoothTransition (1 - 2 * t),
      Real.smoothTransition.contDiff.comp (by fun_prop), rfl⟩
  · exact ⟨fun t => Real.smoothTransition (1 - (t - 5 / 2) ^ 2),
      Real.smoothTransition.contDiff.comp (by fun_prop), rfl⟩

theorem smooth : ContDiff ℝ ∞ r.weight := by
  obtain ⟨u, hu, he⟩ := r.radial
  rw [he]
  exact hu.comp (contDiff_id.norm_sq ℝ)

theorem positive_somewhere : ∃ x, 0 < r.weight x := by
  cases r
  · exact ⟨0, by simp [weight, ballWeight]⟩
  · obtain ⟨x, hx⟩ := exists_norm_eq (E := R3) (show 0 ≤ Real.sqrt (5 / 2) by positivity)
    exact ⟨x, by rw [weight, shellWeight, hx, Real.sq_sqrt (by positivity)]; simp⟩

theorem ball_zero {x : R3} (hx : 3 / 4 ≤ ‖x‖) : ball.weight x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem shell_zero {x : R3} (hx : ‖x‖ ≤ 11 / 10 ∨ 19 / 10 ≤ ‖x‖) : shell.weight x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos]
  rcases hx with h | h
  · rw [← neg_sq]
    exact one_le_pow₀ (by nlinarith [norm_nonneg x])
  · exact one_le_pow₀ (by nlinarith)

def K := tsupport r.weight

theorem ball_bound {x} (hx : x ∈ ball.K) : ‖x‖ ≤ 3 / 4 := by
  have : ball.K ⊆ {x | ‖x‖ ≤ 3 / 4} :=
    closure_minimal (fun _ hy => le_of_not_ge fun h => hy (ball_zero h))
      (isClosed_le continuous_norm continuous_const)
  exact this hx

theorem ball_small {x} (hx : x ∈ ball.K) : ‖x‖ < 1 :=
  lt_of_le_of_lt (ball_bound hx) (by norm_num)

theorem shell_bounds {x} (hx : x ∈ shell.K) : 1 < ‖x‖ ∧ ‖x‖ < 2 := by
  have h₁ : shell.K ⊆ {x | 11 / 10 ≤ ‖x‖} :=
    closure_minimal (fun _ hy => le_of_not_ge fun h => hy (shell_zero (.inl h)))
      (isClosed_le continuous_const continuous_norm)
  have h₂ : shell.K ⊆ {x | ‖x‖ ≤ 19 / 10} :=
    closure_minimal (fun _ hy => le_of_not_ge fun h => hy (shell_zero (.inr h)))
      (isClosed_le continuous_norm continuous_const)
  exact ⟨lt_of_lt_of_le (by norm_num) (h₁ hx), lt_of_le_of_lt (h₂ hx) (by norm_num)⟩

theorem ball_subset : ball.K ⊆ closedBall 0 1 :=
  fun _ hx => mem_closedBall_zero_iff.mpr (ball_small hx).le

theorem shell_subset : shell.K ⊆ VJet.shell :=
  fun _ hx => ⟨(shell_bounds hx).1.le, (shell_bounds hx).2.le⟩

theorem compact : IsCompact r.K := by
  apply (isCompact_closedBall (0 : R3) 2).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  rw [mem_closedBall_zero_iff]
  cases r
  · exact (ball_small hx).le.trans (by norm_num)
  · exact (shell_bounds hx).2.le

theorem subset_K : Function.support r.weight ⊆ r.K := subset_closure

theorem nonempty_K : r.K.Nonempty := by
  obtain ⟨x, hx⟩ := r.positive_somewhere
  exact ⟨x, r.subset_K hx.ne'⟩

theorem shell_ne_zero {x} (hx : x ∈ shell.K) : x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans (shell_bounds hx).1)

def mode : Region → (i : ℕ) → R3 → Solid (i + 1) →L[ℝ] R3
  | ball, _ => Solid.gradL
  | shell, _ => Solid.outerGradL

def wave {i} (m : Solid (i + 1)) (x) := r.mode i x m

theorem wave_smul {i} (m : Solid (i + 1)) {t : ℝ} (ht : 0 < t) (x) :
    r.wave m (t • x) = t ^ r.deg i • r.wave m x := by
  cases r
  · rw [deg, zpow_natCast]
    exact m.grad_smul _ _
  · rw [deg, zpow_neg, zpow_natCast, ← inv_pow]
    exact m.outerGrad_smul ht _

section
variable [HarmTheory] {i : ℕ}

theorem wave_pot (m : Solid (i + 1)) : IsPotentialOn (r.wave m) r.K := by
  intro x hx
  cases r
  · exact m.pot_grad x
  · exact m.pot_outerGrad (shell_ne_zero hx)

theorem wave_cont (m : Solid (i + 1)) : ContinuousOn (r.wave m) r.K :=
  fun _ hx => (r.wave_pot m _ hx).cd2.continuousAt.continuousWithinAt

theorem dot_regular (m : Solid (i + 1)) (x) :
    dot (m.grad x) x = ((i : ℝ) + 1) * m.eval x := by
  rw [← m.grad_eval, dot_grad_real, euler_homog ((i + 1 : ℕ) : ℤ)
    ((m.harm_eval x).smooth.differentiableAt (by simp))]
  · simp
  · intro t _
    rw [m.eval_smul, zpow_natCast, smul_eq_mul]

theorem dot_outer (m : Solid (i + 1)) {x} (hx : x ≠ 0) :
    dot (m.outerGrad x) x = (-((i : ℝ) + 2)) * m.outer x := by
  rw [← m.grad_outer hx, dot_grad_real, euler_homog (-((i + 2 : ℕ) : ℤ))
    ((m.harm_outer hx).smooth.differentiableAt (by simp))]
  · simp
  · intro t ht
    rw [m.outer_smul ht, zpow_neg, zpow_natCast, smul_eq_mul, inv_pow]

theorem eval_zero (m : Solid (i + 1)) {x} (hx : x ∈ r.K)
    (h : r.wave m x = 0) : m.eval x = 0 := by
  cases r
  · change m.grad x = 0 at h
    have hz := (dot_regular m x).symm
    rw [h, dot_zero_left] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  · change m.outerGrad x = 0 at h
    have hne := shell_ne_zero hx
    have hz := (dot_outer m hne).symm
    rw [h, dot_zero_left, m.outer_eq, ← mul_assoc] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))

theorem wave_separates (m : Solid (i + 1)) (h : ∀ x, 0 < r.weight x → r.wave m x = 0) :
    m = 0 := by
  obtain ⟨x, hx⟩ := r.positive_somewhere
  have hz : m.eval =ᶠ[𝓝 x] 0 := by
    filter_upwards [r.smooth.continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact r.eval_zero m (r.subset_K hy.ne') (h y hy)
  have hm := (hz.iteratedFDeriv ℝ (i + 1)).self_of_nhds
  rw [m.deriv_eval, iteratedFDeriv_zero, Pi.zero_apply] at hm
  exact Solid.ext ((smul_eq_zero.mp hm).resolve_left (by positivity))

end

/-! ### Gluing across the support boundary and integrating -/

/-- Pointwise support condition: vanishes wherever the weight vanishes. -/
def Supp {E : Type} [Zero E] (f : R3 → E) := ∀ x, r.weight x = 0 → f x = 0

namespace Supp

variable {r} {E : Type}

theorem off [Zero E] {f : R3 → E} (h : r.Supp f) {x} (hx : x ∉ r.K) : f x = 0 :=
  h x (not_not.mp (mt (@r.subset_K x) hx))

theorem compact [Zero E] {f : R3 → E} (h : r.Supp f) : HasCompactSupport f :=
  .of_support_subset_isCompact r.compact (fun _ hy => by_contra fun hx => hy (h.off hx))

theorem continuous [TopologicalSpace E] [Zero E] {f} (h : r.Supp (E := E) f)
    (hc : ContinuousOn f r.K) : Continuous f := by
  let s := {x | r.weight x = 0}
  have hs : ContinuousOn f s := continuousOn_const.congr (fun x hx => h x hx)
  have hall : r.K ∪ s = univ := eq_univ_of_forall fun _ =>
    or_iff_not_imp_right.mpr fun hx => r.subset_K hx
  rw [← continuousOn_univ, ← hall]
  exact hc.union_of_isClosed hs r.compact.isClosed
    (isClosed_eq r.smooth.continuous continuous_const)

variable [NormedAddCommGroup E] {f : R3 → E}

theorem integrable (h : r.Supp f) (hc : ContinuousOn f r.K) : Integrable f :=
  (h.continuous hc).integrable_of_hasCompactSupport h.compact

variable [NormedSpace ℝ E]

theorem integral_eq (h : r.Supp f) : (∫ x, f x) = ∫ x in r.K, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => h.off)).symm

theorem norm_le (h : r.Supp f) {A : ℝ} (hb : ∀ x ∈ r.K, ‖f x‖ ≤ A) :
    ‖∫ x, f x‖ ≤ A * volume.real r.K := by
  rw [h.integral_eq]
  exact norm_setIntegral_le_of_norm_le_const r.compact.measure_lt_top hb

theorem smooth (h : r.Supp f) {n} (hc : ∀ x ∈ r.K, ContDiffAt ℝ n f x) :
    ContDiff ℝ n f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ r.K
  · exact hc x hx
  · apply contDiffAt_const (c := 0) |>.congr_of_eventuallyEq
    filter_upwards [r.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact h.off hy

end Supp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem supp_smul (f : R3 → E) : r.Supp (fun x => r.weight x • f x) :=
  fun _ hx => by simp [hx]

/-! ### Pairings and full jets -/

theorem mode_cont [HarmTheory] (i) : ContinuousOn (r.mode i) r.K :=
  continuousOn_clm_apply.mpr (fun m => r.wave_cont m)

def pair (v w : R3 → R3) : ℝ := ∫ x, r.weight x * ⟪v x, w x⟫

variable {v v' w : R3 → R3}

theorem pair_comm (v w) : r.pair v w = r.pair w v := by
  simp [pair, real_inner_comm]

theorem int_pair (hv : ContinuousOn v r.K) (hw : ContinuousOn w r.K) :
    Integrable (fun x => r.weight x * ⟪v x, w x⟫) :=
  (r.supp_smul _).integrable (r.smooth.continuous.continuousOn.smul (hv.inner hw))

theorem pair_sub (hv : ContinuousOn v r.K) (hv' : ContinuousOn v' r.K)
    (hw : ContinuousOn w r.K) :
    r.pair (v - v') w = r.pair v w - r.pair v' w := by
  simp only [pair, Pi.sub_apply, inner_sub_left, mul_sub]
  exact integral_sub (r.int_pair hv hw) (r.int_pair hv' hw)

theorem pair_smul (c : ℝ) (v w) : r.pair (c • v) w = c * r.pair v w := by
  simp [pair, real_inner_smul_left, mul_left_comm _ c, integral_const_mul]

def field : Region → {d : ℕ} → VJet d → R3 → R3
  | ball, _ => eval
  | shell, _ => VJet.outer

variable {d : ℕ}

theorem field_sum (j : VJet d) (x) :
    r.field j x = ∑ i, r.wave (j i) x := by
  cases r
  · exact j.eval_eq_sum x
  · exact j.outer_eq_sum x

theorem field_cont [HarmTheory] (j : VJet d) : ContinuousOn (r.field j) r.K := by
  rw [funext (r.field_sum j)]
  exact continuousOn_finsetSum _ fun _ _ => r.wave_cont _

theorem field_single (i : Fin (d + 1)) (m : Solid (i.1 + 1)) :
    r.field (Pi.single i m : VJet d) = r.wave m := by
  cases r
  · exact eval_single i m
  · exact outer_single i m

theorem pair_field [HarmTheory] (j : VJet d) (hw : ContinuousOn w r.K) :
    r.pair (r.field j) w = ∑ i, r.pair (r.wave (j i)) w := by
  simp only [pair, field_sum, sum_inner, Finset.mul_sum]
  exact integral_finsetSum _ fun _ _ => r.int_pair (r.wave_cont _) hw

theorem pair_wave_faithful [HarmTheory] {i} (m : Solid (i + 1))
    (h : r.pair (r.wave m) (r.wave m) = 0) : m = 0 := by
  apply r.wave_separates
  let f (x) := r.weight x * ⟪r.wave m x, r.wave m x⟫
  have hc : Continuous f := (r.supp_smul _).continuous
    (r.smooth.continuous.continuousOn.smul ((r.wave_cont m).inner (r.wave_cont m)))
  have hn : 0 ≤ f := fun x => mul_nonneg (r.weight_nonneg x) real_inner_self_nonneg
  have hi : Integrable f := r.int_pair (r.wave_cont _) (r.wave_cont _)
  have hz : f = 0 := (hc.ae_eq_iff_eq _ continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg hn hi).mp h)
  exact fun x hx => inner_self_eq_zero.mp ((mul_eq_zero.mp (congrFun hz x)).resolve_left hx.ne')

end Region

/-! ## Radial component of a potential flow

Projection, filling and the exterior expansion all use some of
these identities.
-/

variable {x : R3} {v : R3 → R3}

def radialOf (v : R3 → R3) (x : R3) := dot (v x) x

private theorem diff_id : DifferentiableAt ℝ (fun y => y) x := differentiableAt_id

theorem radial_grad (hv : IsPotentialAt v x) :
    grad (radialOf v) x = v x + fderiv ℝ v x x := by
  unfold radialOf
  rw [grad_dot (hv.cd2.differentiableAt (by decide)) diff_id,
    curl_eq_zero_iff.mp hv.curl_zero, jacobian_eq_fderiv, jacobian_eq_fderiv, add_comm]
  congr 1
  ext i
  simp [transp_apply]

theorem curl_radial (h : IsPotentialAt v x) :
    curl (fun y => cross y (v y)) x = -v x - grad (radialOf v) x := by
  rw [curl_cross diff_id (h.cd2.differentiableAt
    (by decide)), coordDivergence_identity, h.coordDivergence_zero,
    advect_eq_fderiv, advect_eq_fderiv, fderiv_fun_id, ContinuousLinearMap.id_apply, radial_grad h]
  module

theorem radial_harm (hv : IsPotentialAt v x) : IsHarmonicAt (radialOf v) x := by
  refine ⟨contDiffAt_dot hv.cd2 contDiffAt_id, ?_⟩
  filter_upwards [hv.eventually] with y hy
  have h : ContDiffAt ℝ 2 (radialOf v) y := contDiffAt_dot hy.cd2 contDiffAt_id
  have e : curl (fun z => cross z (v z)) =ᶠ[𝓝 y] fun z => -v z - grad (radialOf v) z :=
    hy.eventually.mono fun _ hz => curl_radial hz
  have z : coordDivergence (curl (fun z => cross z (v z))) y = 0 :=
    coordDivergence_curl (contDiffAt_cross contDiffAt_id hy.cd2)
  have dv : DifferentiableAt ℝ (fun z => -v z) y := (hy.cd2.differentiableAt (by decide)).neg
  rw [coordDivergence_op.congr e, coordDivergence_op.sub dv
    ((contDiffAt_grad h (by decide)).differentiableAt one_ne_zero),
    coordDivergence_op.neg, hy.coordDivergence_zero,
      coordDivergence_grad h, neg_zero, zero_sub, neg_eq_zero] at z
  exact z

theorem Region.radial_wave (r : Region) {i} (m : Solid (i + 1)) (h : IsPotentialAt (r.wave m) x) :
    grad (radialOf (r.wave m)) x = ((r.deg i : ℝ) + 1) • r.wave m x := by
  rw [radial_grad h, add_smul, one_smul, add_comm,
    euler_homog _ (h.cd2.differentiableAt (by decide)) (fun t ht => r.wave_smul m ht x)]

theorem Region.curl_wave (r : Region) {i} (m : Solid (i + 1)) (h : IsPotentialAt (r.wave m) x) :
    curl (fun y => cross y (r.wave m y)) x = (-2 - (r.deg i : ℝ)) • r.wave m x := by
  rw [curl_radial h, r.radial_wave m h]
  module

theorem radial_ray {t : ℝ} (hv : IsPotentialAt v (t • x)) :
    HasDerivAt (fun t => t • v (t • x)) (grad (radialOf v) (t • x)) t := by
  rw [radial_grad hv, map_smul, add_comm]
  have hd := hv.cd2.differentiableAt (by decide)
  simpa using! (hasDerivAt_id' t).smul (hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_smul t x))

end SolidHarmonic.HarmProof

end

/-! ## Filling the interior of exterior potential fields

We cut off a vector potential and take its curl, as in the extension
proposition of Paper III.
-/

namespace SolidHarmonic.HarmProof
open VJet

namespace Fill

variable {d : ℕ} {x : R3}

theorem cut_low (hx : ‖x‖ ≤ 1 / 2) : fillCut =ᶠ[𝓝 x] fun _ => 0 := by
  have h : 3 * ‖x‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg x]
  have hc : Continuous (fun x : R3 => 3 * ‖x‖ ^ 2 - 1) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (ge_mem_nhds h)] with y hy
  exact Real.smoothTransition.zero_of_nonpos hy

theorem cut_high (hx : 1 ≤ ‖x‖) : fillCut =ᶠ[𝓝 x] fun _ => 1 := by
  have h : 1 < 3 * ‖x‖ ^ 2 - 1 := by nlinarith
  have hc : Continuous (fun x : R3 => 3 * ‖x‖ ^ 2 - 1) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (le_mem_nhds h)] with y hy
  exact Real.smoothTransition.one_of_one_le hy

theorem fill_unit_const {c : ℝ} (h : fillCut =ᶠ[𝓝 x] fun _ => c) (d) :
    fillUnitL (d := d) x = c • outerL x := by
  simp [fillUnitL, h.self_of_nhds, grad_op.congr h, grad_op.const]

theorem unit_low (d) (hx : ‖x‖ ≤ 1 / 2) : fillUnitL (d := d) x = 0 := by
  rw [fill_unit_const (cut_low hx)]
  exact zero_smul ℝ (outerL (d := d) x)

theorem unit_high (d) (hx : 1 ≤ ‖x‖) : fillUnitL (d := d) =ᶠ[𝓝 x] outerL := by
  filter_upwards [(cut_high hx).eventuallyEq_nhds] with y hy
  rw [fill_unit_const hy, one_smul]

theorem unit_zero (d) : fillUnitL (d := d) =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [closedBall_mem_nhds (0 : R3) (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  exact unit_low d (mem_closedBall_zero_iff.mp hx)

theorem cut_gev : LocallyGevrey fillCut := fun _ =>
  ((gevreyAt_const.mul gevreyAt_id.norm_sq).sub gevreyAt_const).smoothTransition

theorem cut_grad_gev : LocallyGevrey (grad fillCut) := by
  intro x
  exact gevreyAt_piLp.mpr (fun i => (cut_gev x).fderiv_right.clm_apply
    (gevreyAt_const (c := unitVec i)))

variable [HarmTheory]

theorem potential_cd (d) (hx : x ≠ 0) :
    ContDiffAt ℝ ω (vectorPotentialL (d := d)) x :=
  (crossCLM ℝ).contDiff.contDiffAt.clm_comp ((contDiffAt_outerL d hx).clm_comp contDiffAt_const)

theorem unit_gev (d) : LocallyGevrey (fillUnitL (d := d)) := by
  intro x
  by_cases hx : x = 0
  · exact gevreyAt_const.congr (hx.symm ▸ unit_zero d)
  · exact ((cut_gev x).smul (contDiffAt_gevreyAt (contDiffAt_outerL d hx))).add
      (((continuousLinearMap_gevreyAt (crossCLM ℝ)).comp (cut_grad_gev x)).clm_comp
        (contDiffAt_gevreyAt (potential_cd d hx)))

theorem curl_one {i} (m : Solid (i + 1)) (hx : x ≠ 0) :
    curl (fun x => cross x (m.outerGrad x)) x = ((i : ℝ) + 1) • m.outerGrad x := by
  have he := Region.shell.curl_wave m (m.pot_outerGrad hx)
  simp only [Region.deg] at he
  push_cast at he
  rw [show (i : ℝ) + 1 = -2 - -((i : ℝ) + 3) by ring]
  exact he

theorem potential_curl (j : VJet d) (hx : x ≠ 0) :
    curl (fun y => vectorPotentialL y j) x = j.outer x := by
  let k := divideDegree j
  have he (y) : vectorPotentialL y j = ∑ i, cross y ((k i).outerGrad y) := by
    change crossCLM ℝ y (k.outer y) = _
    rw [outer_eq_sum, map_sum]
    rfl
  rw [funext he, curl_op.sum, outer_eq_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [curl_one _ hx, show k i = ((i.1 : ℝ) + 1)⁻¹ • j i from rfl, Solid.outerGrad,
      map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rfl
  · exact fun i _ => differentiableAt_cross differentiableAt_id
      (((k i).pot_outerGrad hx).cd2.differentiableAt (by norm_num))

theorem fill_curl (j : VJet d) (hx : x ≠ 0) :
    fillUnitL x j = curl (fun y => fillCut y • vectorPotentialL y j) x := by
  have h : DifferentiableAt ℝ (fun y => vectorPotentialL y j) x :=
    ((potential_cd d hx).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [curl_smul ((cut_gev x).differentiableAt) h, potential_curl j hx, add_comm (cross _ _)]
  rfl

theorem unit_coordDivergence (j : VJet d) (x) : coordDivergence (fun x => fillUnitL x j) x = 0 := by
  by_cases hx : x = 0
  · subst x
    have h : (fun x => fillUnitL x j) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [unit_zero d] with x hx
      simp [hx]
    rw [coordDivergence_op.congr h, coordDivergence_op.const]
  · have h : (fun x => fillUnitL x j) =ᶠ[𝓝 x] curl (fun y => fillCut y • vectorPotentialL y j) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact fill_curl j hy
    rw [coordDivergence_op.congr h]
    have hle : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
    exact coordDivergence_curl (((cut_gev x).contDiffAt.of_le hle).smul
      (((potential_cd d hx).of_le le_top).clm_apply contDiffAt_const))

theorem unit_bound (d) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ x k, JetBoundAt k 2 r (fillUnitL (d := d)) x C := by
  obtain ⟨r, hr, A, hA, ha⟩ := (unit_gev d).gOn.jetOn (isCompact_closedBall 0 1)
  refine ⟨r, A, hr, hA, fun x k => ?_⟩
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact ha k x (mem_closedBall_zero_iff.mpr hx)
  -- Scale from the unit sphere using agreement with the outer potential field.
  have hp := one_pos.trans hx
  have hi := inv_le_one_of_one_le₀ hx.le
  have he : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hp)
  have hj := (radial_outer d _ hp).jetNorm hp (mul_le_of_le_one_left hr.le hi)
    ((ha k _ (mem_closedBall_zero_iff.mpr he.le)).congr (unit_high d he.ge).symm)
  rw [max_eq_left hi, one_pow, mul_one] at hj
  exact (hj.congr (unit_high d hx.le)).weaken
    (mul_le_of_le_one_right hA.le (pow_le_one₀ (by positivity) hi))

public theorem filling : Filling where
  contDiff_fillL d r := by
    unfold fillL
    refine ContDiff.clm_comp ?_ contDiff_const
    exact (unit_gev d).contDiff.comp (by fun_prop)
  fillL_zero d r hr x hx := by
    have h : ‖r⁻¹ • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr]
      simpa [div_eq_mul_inv] using hx
    rw [fillL, unit_low d h]
    exact ContinuousLinearMap.ext fun _ => rfl
  fillL_outer d r hr x hx := by
    have h : 1 ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hr, mul_one]
      exact hx
    rw [fillL, (unit_high d h).self_of_nhds]
    apply ContinuousLinearMap.ext
    intro j
    change (scaleOut r j).outer _ = j.outer x
    rw [outer_scaleOut _ hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  coordDivergence_fill j r x := by
    change coordDivergence (fun y => (fun z => fillUnitL z (scaleOut r j)) (r⁻¹ • y)) x = _
    rw [coordDivergence_op.comp_smul (fun z => fillUnitL z (scaleOut r j)),
      unit_coordDivergence, smul_zero]
  extension_bound d R := by
    obtain ⟨r, hr, A, hA, ha⟩ :=
      (contDiff_gev (contDiff_evalL d)).gOn.jetOn (isCompact_closedBall 0 2)
    obtain ⟨s, B, hs, _, hb⟩ := unit_bound d
    let L : R3 →L[ℝ] R3 := R⁻¹ • .id ℝ _
    let P := (ContinuousLinearMap.compL ℝ (VJet d) (VJet d) R3).flip (scaleOut R)
    let t := min r (s / (‖L‖ + 1))
    have ht : 0 < t := by unfold t; positivity
    have hL : ‖L‖ * t ≤ s := calc
      _ ≤ (‖L‖ + 1) * t := by rw [add_mul, one_mul]; exact le_add_of_nonneg_right ht.le
      _ ≤ _ := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
    refine ⟨t, max A (‖P‖ * B), ht, by positivity, fun k x hx => ?_, fun k x _ => ?_⟩
    · exact ((ha k x hx).shrink (min_le_left _ _)).weaken (le_max_left _ _)
    · exact (((hb (L x) k).precomp L hL).map P).weaken (le_max_right _ _)

end Fill
end SolidHarmonic.HarmProof

end

end OAI.Analysis.Harmonic
