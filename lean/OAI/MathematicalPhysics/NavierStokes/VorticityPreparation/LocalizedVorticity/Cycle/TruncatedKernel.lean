module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Cartan
import OAI.Analysis.VectorCalculus.Solenoidal
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Analysis.VectorCalculus.Volume

/-!
# The truncated kernel

`K N` is a Gaussian truncated at radius N^0.04 in cell coordinates. Its
jet costs matter (we will smooth final profiles with this kernel before
handing them to the rest of the construction); we used a Gevrey cutoff.

* Elementary estimates, including the error in replacing heat flow by
  convolution with this kernel (`KernelOK.trunc`).
* Toolkit to analyze compositions: identities and local estimates for
  `filterK`. Here the truncation is the main point; among other things
  we can work with smooth functions without any hypotheses at infinity.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped ContDiff Real Topology

namespace VorticityPreparation.LocalizedVorticity.Cycle
open scoped FastNormed FastVector

structure KernelOK (N : ℝ) : Prop where
  big : 2 ^ (1000000 : ℝ) ≤ N

theorem eventually_kernel : ∀ᶠ N in atTop, KernelOK N := by
  filter_upwards [eventually_ge_atTop _] with N h
  exact ⟨h⟩

def off (i : Fin 3) : Fin 3 := if i = 1 then 2 else 1
def sgn (i : Fin 3) : ℝ := if i = 1 then 1 else if i = 2 then -1 else 0

theorem norm_sgn (i : Fin 3) : ‖sgn i‖ ≤ 1 := by unfold sgn; split_ifs <;> simp

/-- Curl of a potential along the first axis. -/
theorem curl_first {𝕜 : Type} [RCLike 𝕜] {f : R3 → 𝕜} {x : R3}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    curl (fun y => f y • unitVec 0) x i = sgn i • partialDeriv (off i) f x := by
  simp [curl_smul hf (differentiableAt_const _), curl_op.const, cross]
  fin_cases i <;> simp [sgn, off]

variable {N : ℝ} {x : R3}

theorem negligible_pos : 0 < negligible N := Real.exp_pos _

/-! ## Bounds on the kernel -/

theorem K_smooth (N) : ContDiff ℝ ∞ (K N) :=
  (contDiff_gaussianKernel _).mul contDiff_cutBall

theorem K_nonneg (N x) : 0 ≤ K N x :=
  mul_nonneg (gaussianKernel_nonneg ..) cutBall_nonneg

theorem K_le (N x) : K N x ≤ gaussianKernel (1 : ℝ) x :=
  mul_le_of_le_one_right (gaussianKernel_nonneg ..) cutBall_le_one

theorem K_even (x) : K N (-x) = K N x := by
  simp [K, gaussianKernel_real, cutBall]

theorem J_coord (x i) : J N x i = sgn i • partialDeriv (off i) (K N) x :=
  curl_first ((K_smooth N).differentiable (by simp) x) i

namespace KernelOK
variable (m : KernelOK N)
include m

theorem radius_big : 100000 ≤ radius N := by unfold radius; pay [m.big]

private theorem gap : radius N / 2 < radius N := half_lt_self (by pay [m.radius_big])

theorem supp (hx : radius N < ‖x‖) : K N x = 0 := by
  rw [K, cutBall_zero (by pay [m.radius_big]) m.gap (by simpa using hx.le), mul_zero]

theorem tsupp : tsupport (K N) ⊆ Metric.closedBall 0 (radius N) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (m.supp h)

theorem compact : HasCompactSupport (K N) :=
  (isCompact_closedBall ..).of_isClosed_subset isClosed_closure m.tsupp

theorem pd_supp (hx : radius N < ‖x‖) (i) : partialDeriv i (K N) x = 0 := by
  by_contra h
  have := m.tsupp (tsupport_partialDeriv_subset i (subset_closure h))
  simp [hx.not_ge] at this

theorem J_supp (hx : radius N < ‖x‖) : J N x = 0 := by
  ext i
  rw [J_coord, m.pd_supp hx, smul_zero]
  rfl

private theorem cut (k : ℕ) (x : R3) :
    JetBoundAt k 2 1 (cutBall 0 (radius N / 2) (radius N)) x 36 := by
  refine (jetAt_cutBall (by pay [m.radius_big]) m.gap).shrink ?_
  linarith only [m.radius_big]

theorem jet (k x) : JetBoundAt k 2 1 (K N) x 108 := by
  have h := (jetAt_gauss_one k x).mono le_rfl one_le_two le_rfl
  refine (h.mul (m.cut k x)).weaken ?_
  have h' : Real.exp (1 - ‖x‖ ^ 2 / 8) ≤ 3 :=
    (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))).trans Real.exp_one_lt_three.le
  linarith only [h']

theorem lip (x y) : ‖K N x - K N y‖ ≤ N ^ (0.01 : ℝ) * ‖x - y‖ :=
  JetBoundOn.norm_sub_le_unit (fun z _ => (m.jet 1 z).weaken (by pay [m.big]))
    le_rfl convex_univ (mem_univ _) (mem_univ _)

theorem J_lip (x y) : ‖J N x - J N y‖ ≤ N ^ (0.01 : ℝ) * ‖x - y‖ := by
  apply JetBoundOn.norm_sub_le_unit (k := 1) (σ := 2) _ le_rfl convex_univ (mem_univ _) (mem_univ _)
  intro z _
  refine (((m.jet _ z).smul (JetBoundAt.const (unitVec 0))).curl zero_lt_one).weaken ?_
  norm_num [pdCost]
  pay [m.big]

/-! ## Tail estimates -/

/-- Gevrey-2 jet norm (any order) of the truncation error is negligible (in fact,
dominated by negligible times a Gaussian). In the inner region the
error is exactly zero. -/
private theorem tail (k : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hx : radius N / 2 ≤ ‖x‖ → negligible N / 10000 * Real.exp (-‖x‖ ^ 2 / 16) ≤ A) :
    JetBoundAt k 2 1 (fun y => K N y - gaussianKernel (1 : ℝ) y) x A := by
  rcases lt_or_ge ‖x‖ (radius N / 2) with hi | hi
  · refine (JetBoundAt.zero.congr ?_).weaken ha
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hi)] with y hy
    rw [K, cutBall_one m.gap (by simpa using hy.le), mul_one, sub_self]
  have h := (jetAt_gauss_one k x).mono le_rfl one_le_two le_rfl
  refine ((h.mul ((m.cut k x).sub (JetBoundAt.const 1))).congr ?_).weaken (le_trans ?_ (hx hi))
  · simp [K, mul_sub]
  norm_num
  have hx2 : 1000000 + N ^ (0.035 : ℝ) ≤ ‖x‖ ^ 2 / 16 := by
    unfold radius at hi
    pay [m.big, hi]
  unfold negligible
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_assoc, ← Real.exp_add]
  grw [show (37 : ℝ) * 10000 ≤ Real.exp 370000 by linarith only [Real.add_one_le_exp 370000]]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hx2]

omit m in
private theorem tail_pd {A : ℝ}
    (h : JetBoundAt 1 2 1 (fun y => K N y - gaussianKernel (1 : ℝ) y) x A) :
    ∀ i, ‖partialDeriv i (K N) x - (-x i / 2) * gaussianKernel (1 : ℝ) x‖ ≤ A := by
  intro i
  have hp := (h.partialDeriv (k := 0) i zero_lt_one).norm_le
  rw [partialDeriv_sub i ((K_smooth N).differentiable (by simp) x)
    ((contDiff_gaussianKernel _).differentiable (by simp) x)] at hp
  simpa [pdCost, partialDeriv_gaussianKernel] using hp

omit m in
private theorem tail_J {A : ℝ}
    (h : JetBoundAt 1 2 1 (fun y => K N y - gaussianKernel (1 : ℝ) y) x A) :
    ‖J N x - gaussianKernel (1 : ℝ) x • axial x‖ ≤ 3 * A := by
  refine (norm_le_sum_coord _).trans ((Finset.sum_le_sum (g := fun _ => A) ?_).trans (by simp))
  intro i _
  have hax : axial x i = sgn i * (-x (off i) / 2) := by
    fin_cases i <;> simp [axial, sgn, off, neg_div]
  rw [PiLp.sub_apply, J_coord, PiLp.smul_apply, hax, smul_eq_mul, smul_eq_mul,
    mul_comm (gaussianKernel ..), mul_assoc, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sgn i)).trans (tail_pd h _)

private theorem tail_unif (x) :
    JetBoundAt 1 2 1 (fun y => K N y - gaussianKernel (1 : ℝ) y) x (negligible N / 10000) := by
  have : 0 ≤ negligible N / 10000 := div_nonneg negligible_pos.le (by norm_num)
  exact m.tail 1 this fun _ =>
    mul_le_of_le_one_right this (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg ‖x‖]))

theorem J_approx (x) :
    ‖J N x - gaussianKernel (1 : ℝ) x • axial x‖ ≤ negligible N :=
  (tail_J (m.tail_unif x)).trans (by linarith only [negligible_pos (N := N)])

theorem J_eq (hx : ‖x‖ ≤ 2) :
    J N x = gaussianKernel (1 : ℝ) x • axial x := by
  have h := m.tail (x := x) 1 (A := 0) le_rfl fun hi => by
    exfalso
    linarith only [m.radius_big, hx, hi]
  simpa [sub_eq_zero] using tail_J h

/-- Even for the truncated kernel there's a useful approximate formula
for ∂K in terms of K. Used to show near-positivity of the scalar
transport scheme. -/
theorem pd_shift (hx : ‖x‖ ≤ radius N) (i) :
    ‖partialDeriv i (K N) x - (-x i / 2) * K N x‖ ≤ radius N * negligible N := by
  rw [← sub_sub_sub_cancel_right _ _ ((-x i / 2) * gaussianKernel (1 : ℝ) x), ← mul_sub]
  have h := m.tail_unif x
  pay [tail_pd h i, h.norm_le, (PiLp.norm_apply_le x i).trans hx,
    m.radius_big, negligible_pos (N := N)]

private theorem tail_norm (x) :
    ‖K N x - gaussianKernel (1 : ℝ) x‖ ≤ negligible N / 2 * gaussianKernel (4 : ℝ) x := by
  have hn := negligible_pos (N := N)
  refine (m.tail 0 (mul_nonneg (by positivity) (gaussianKernel_nonneg ..)) ?_).norm_le
  intro _
  rw [gaussianKernel_real, show (16 : ℝ) = 4 * 4 by norm_num]
  pay [hn, Real.two_le_pi, Real.pi_le_four, Real.exp_pos (-‖x‖ ^ 2 / (4 * 4))]

end KernelOK

/-! ## Approximation of the heat kernel -/

variable {E F Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace KernelOK
variable (m : KernelOK N) {f g : R3 → E}
include m

theorem integrable : Integrable (K N) :=
  (K_smooth N).continuous.integrable_of_hasCompactSupport m.compact

theorem integrable_smul (hf : Continuous f) :
    Integrable (fun x => K N x • f x) :=
  ((K_smooth N).continuous.smul hf).integrable_of_hasCompactSupport m.compact.smul_right

theorem mass_le : ∫ x, K N x ≤ (1 : ℝ) := by
  exact (integral_mono m.integrable (integrable_gaussianKernel (by norm_num)) (K_le N)).trans_eq
    (integral_gaussianKernel (by norm_num))

private theorem trunc_aux {M} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ x, gaussianKernel (1 : ℝ) x • f x) - ∫ x, K N x • f x‖ ≤ negligible N / 2 * M := by
  rw [← integral_sub _ (m.integrable_smul hf)]
  · refine (norm_integral_le_of_norm_le
      ((integrable_gaussianKernel (z := (4 : ℝ)) (d := 3) (by norm_num)).const_mul
        (negligible N / 2 * M)) ?_).trans ?_
    · refine ae_of_all _ fun x => ?_
      rw [← sub_smul, norm_smul, norm_sub_rev, mul_right_comm _ M]
      exact mul_le_mul (m.tail_norm x) (hb x) (norm_nonneg _)
        ((norm_nonneg _).trans (m.tail_norm x))
    · rw [integral_const_mul, integral_gaussianKernel (by norm_num), mul_one]
  · exact (integrable_gaussianKernel (by norm_num)).smul_bdd _ hf.aestronglyMeasurable (.of_forall hb)

theorem mass : ‖1 - ∫ x, K N x‖ ≤ negligible N / 2 := by
  simpa [integral_gaussianKernel (z := (1 : ℝ)) (by norm_num)] using
    m.trunc_aux (f := fun _ => (1 : ℝ)) (M := 1) continuous_const (by simp)

/-- Heat step versus filter, including dilation by cell size h. -/
theorem trunc {h r M : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ M) (x) :
    ‖heat ((h * r) ^ 2) f (h • x) - filterK N r (fun y => f (h • y)) x‖ ≤
      negligible N / 2 * M := by
  have ht := heat_zoom zero_lt_one (mul_pos hh hr) f (h • x) 0
  rw [smul_zero, add_zero, mul_one] at ht
  rw [ht, heat, ite_eq_right one_ne_zero, convolution_lsmul]
  simp only [filterK, smul_sub, smul_smul, zero_sub, smul_neg, ← sub_eq_add_neg]
  exact m.trunc_aux (hf.comp (by fun_prop)) (fun y => hb _)

/-! ## Filter identities -/

theorem filt_int (hf : Continuous f) (r : ℝ) (y) :
    Integrable (fun x => K N x • f (y - r • x)) :=
  m.integrable_smul (hf.comp (by fun_prop))

omit m in
theorem filt_zero (r) : filterK N r (fun _ => (0 : E)) = fun _ => 0 := by
  funext; simp [filterK]

theorem filt_add (hf : Continuous f) (hg : Continuous g) (r) :
    filterK N r (fun x => f x + g x) = fun y => filterK N r f y + filterK N r g y := by
  funext
  simp only [filterK, smul_add]
  exact integral_add (m.filt_int hf ..) (m.filt_int hg ..)

theorem filt_sub (hf : Continuous f) (hg : Continuous g) (r) :
    filterK N r (fun x => f x - g x) = fun y => filterK N r f y - filterK N r g y := by
  funext
  simp only [filterK, smul_sub]
  exact integral_sub (m.filt_int hf ..) (m.filt_int hg ..)

theorem filt_map [CompleteSpace E] [CompleteSpace F]
    (hf : Continuous f) (L : E →L[ℝ] F) (r) :
    filterK N r (fun x => L (f x)) = fun y => L (filterK N r f y) := by
  funext
  simp only [filterK, ← map_smul]
  exact L.integral_comp_comm (m.filt_int hf ..)

theorem filt_proj {f : VF} (hf : Continuous f) (i : Fin 3) (r) :
    filterK N r (fun x => f x i) = fun y => filterK N r f y i :=
  m.filt_map hf ((divgCoeff i).restrictScalars ℝ) r

open Metric

private theorem integral_ball (f : R3 → E) :
    (∫ x in closedBall 0 (radius N), K N x • f x) = ∫ x, K N x • f x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [m.supp (by simpa using hx), zero_smul]

omit m in
private theorem joint (hf : ContDiff ℝ ∞ f) (r : ℝ) (y) :
    JointC ∞ (closedBall 0 (radius N)) (fun x z => K N x • f (z - r • x)) y :=
  fun _ _ => (((K_smooth N).comp contDiff_fst).smul
    (hf.comp (contDiff_snd.sub (contDiff_fst.const_smul r)))).contDiffAt

theorem filt_smooth (hf : ContDiff ℝ ∞ f) (r) : ContDiff ℝ ∞ (filterK N r f) := by
  unfold filterK
  simp_rw [← m.integral_ball]
  exact contDiff_iff_contDiffAt.mpr fun y =>
    (joint (N := N) hf r y).integral_contDiffAt volume (isCompact_closedBall ..) le_rfl

/-- Constant-coefficient first-order differential operators commute with filtering.
For example take `curl_op.restrict` or `partialDeriv_op ℝ i`. -/
theorem op_filt [CompleteSpace E] [CompleteSpace F] {D} {A : Fin 3 → E →L[ℝ] F} {C}
    (h : IsDiffOp D A C) (hf : ContDiff ℝ ∞ f) (r) :
    D (filterK N r f) = filterK N r (D f) := by
  funext y
  unfold filterK
  simp_rw [← m.integral_ball]
  rw [h.eq, Bog.diffOp_integral volume (isCompact_closedBall ..)
    ((joint (N := N) hf r y).of_le (by simp)), ← h.eq]
  simp only [h.const_smul, sub_eq_add_neg, h.comp_add_right]

theorem sol_filt {f : VF} (hf : Sol f) (r) : Sol (filterK N r f) where
  smooth := m.filt_smooth hf.smooth r
  div := by
    rw [m.op_filt coordDivergence_op.restrict hf.smooth, hf.div]
    exact filt_zero r

theorem nice_filt (d : Design) (r) : Nice d (filterK N r) where
  sol h := m.sol_filt h r
  add hf hg := m.filt_add hf.smooth.continuous hg.smooth.continuous r
  smul hf b := m.filt_map hf.smooth.continuous (b • ContinuousLinearMap.id ℝ C3) r
  conj hf := m.filt_map hf.smooth.continuous conjVec r
  translate _ _ _ := by funext; simp only [filterK, sub_add_eq_add_sub]

theorem pd_filt_row [CompleteSpace E] (hf : ContDiff ℝ ∞ f) {r} (hr : 0 < r) (i y) :
    partialDeriv i (filterK N r f) y = r⁻¹ • ∫ x, partialDeriv i (K N) x • f (y - r • x) := by
  have hh : ContDiff ℝ 1 (fun x => f (y - r • x)) :=
    (hf.comp (by fun_prop)).of_le (by simp)
  rw [m.op_filt (partialDeriv_op ℝ i) hf,
    ← neg_neg (∫ x, _), ← integral_smul_partialDeriv hh ((K_smooth N).of_le (by simp)) m.compact]
  simp only [filterK, sub_eq_add_neg, ← neg_smul, partialDeriv_comp_smul i (fun z => f (y + z)),
    partialDeriv_comp_add_left, smul_comm _ (-r), integral_smul, neg_neg, inv_smul_smul₀ hr.ne']

/-! ## Transposition -/

omit m in
theorem filt_center {r : ℝ} (hr : 0 < r) (f : R3 → E) (y) :
    filterK N r f y =
      ∫ x, ((r ^ 3)⁻¹ * K N (r⁻¹ • (y - x))) • f x := by
  rw [← integral_sub_left_eq_self
      (fun x => ((r ^ 3)⁻¹ * K N (r⁻¹ • (y - x))) • f x) volume y,
    integral_rescale hr]
  simp [filterK, hr.ne', smul_smul]

theorem integral_filt [CompleteSpace E] [CompleteSpace F] [CompleteSpace Z]
    (B : E →L[ℝ] F →L[ℝ] Z) {g : R3 → F}
    (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g) {r} (hr : 0 < r) :
    (∫ y, B (f y) (filterK N r g y)) = ∫ x, B (filterK N r f x) (g x) := by
  conv_lhs =>
    arg 2; ext y
    rw [← congrFun (m.filt_map hg (B (f y)) r) y, filt_center hr]
  rw [integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = B.flip (g x) (filterK N r f x)
    rw [← congrFun (m.filt_map hf (B.flip (g x)) r) x, filt_center hr]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← neg_sub y x, smul_neg, K_even]
    rfl
  · have hk := (K_smooth N).continuous
    unfold Function.uncurry
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    have h : Continuous (fun p : R3 × R3 => (p.1, p.1 - r • p.2)) := by fun_prop
    refine .of_support_subset_isCompact ((hc.prod m.compact).image h) ?_
    rintro ⟨y, x⟩ hx
    simp only [Function.mem_support] at hx
    refine ⟨(y, r⁻¹ • (y - x)), ⟨subset_closure ?_, subset_closure ?_⟩, by simp [hr.ne']⟩
    · intro he; apply hx; simp [show f y = 0 from he]
    · intro he; apply hx; simp [show K N (r⁻¹ • (y - x)) = 0 from he]

/-! ## Quantitative estimates -/

/-- Smoothing estimate at filter scale. All derivatives can fall on the kernel. -/
theorem jet_filt (hf : ContDiff ℝ ∞ f) {r} (hr : 0 < r) {y M}
    (hb : ∀ x, ‖x - y‖ ≤ 4 * radius N * r → ‖f x‖ ≤ M) (k) :
    JetBoundAt k 2 r (filterK N r f) y (N * M) := by
  let R := 4 * radius N * r
  let F (x t) := ((r ^ 3)⁻¹ * K N (r⁻¹ • (t - x))) • f x
  have hR : 0 < R := by unfold R; pay [m.radius_big, hr]
  have germ : filterK N r f =ᶠ[𝓝 y] fun t => ∫ x in closedBall y R, F x t := by
    filter_upwards [closedBall_mem_nhds y hr] with t ht
    rw [filt_center hr]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    rw [m.supp, mul_zero, zero_smul]
    have h := lt_of_not_ge (show ¬ ‖x - y‖ ≤ 4 * radius N * r from hx)
    pay [h, hr, m.radius_big, show ‖t - y‖ ≤ r from ht,
      norm_sub_le_norm_sub_add_norm_sub x t y, norm_sub_rev x t]
  have hc : JointC k (closedBall y R) F y := by
    have h : ContDiff ℝ ∞ (Function.uncurry F) :=
      (contDiff_const.mul ((K_smooth N).comp (by fun_prop))).smul (hf.comp contDiff_fst)
    exact fun _ _ => (h.of_le (nat_le_infty k)).contDiffAt
  refine ((hc.integral_jetAt_const volume (isCompact_closedBall ..)
    (C := ‖(r ^ 3)⁻¹‖ * 108 * M) ?_).congr germ).weaken ?_
  · intro x hx
    unfold F
    refine ((JetBoundAt.const _).mul ?_).smul ((JetBoundAt.const _).weaken (hb x hx))
    simp_rw [sub_eq_neg_add, smul_add]
    exact (m.jet k _).pull (a := r⁻¹ • -x) (r⁻¹ • ContinuousLinearMap.id ℝ R3)
      (by simp [norm_smul, abs_of_pos hr, hr.ne'])
  · pay [m.big, hr, volume_closedBall_le y hR.le, hb y (by rw [sub_self, norm_zero]; exact hR.le),
      show radius N = N ^ (0.04 : ℝ) from rfl]

theorem filt_le {r y A} (hr : 0 ≤ r)
    (hf : ∀ x, ‖x - y‖ ≤ radius N * r → ‖f x‖ ≤ A) :
    ‖filterK N r f y‖ ≤ A := by
  have ha := (norm_nonneg _).trans (hf y (by rw [sub_self, norm_zero]; pay [m.radius_big, hr]))
  refine (norm_integral_le_of_norm_le (m.integrable.mul_const A) ?_).trans ?_
  · refine ae_of_all _ fun x => ?_
    rw [norm_smul, Real.norm_of_nonneg (K_nonneg N x)]
    rcases le_or_gt ‖x‖ (radius N) with h | h
    · refine mul_le_mul_of_nonneg_left (hf _ ?_) (K_nonneg N _)
      rw [sub_right_comm, sub_self, zero_sub, norm_neg]
      pay [h, hr]
    · simp [m.supp h]
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left ha m.mass_le

/-- Action on affine functions, written at a center. -/
theorem filt_affine [CompleteSpace E] (b : E) (L : R3 →L[ℝ] E) (r y) :
    filterK N r (fun x => b + L (x - y)) y = (∫ x, K N x) • b := by
  rw [m.filt_add continuous_const (by fun_prop)]
  simp only [filterK, integral_smul_const, sub_right_comm y _ y, sub_self, zero_sub,
    add_eq_left, map_neg, smul_neg, integral_neg, neg_eq_zero]
  have h := integral_neg_eq_self (fun x => K N x • L (r • x)) volume
  simp only [K_even, smul_neg, map_neg, integral_neg] at h
  apply (smul_eq_zero_iff_right (show (2 : ℝ) ≠ 0 by norm_num)).mp
  rw [two_smul ℝ, ← neg_eq_iff_add_eq_zero]
  exact h

theorem filt_id (r y) :
    filterK N r (fun x => x) y = (∫ x, K N x) • y := by
  simpa using m.filt_affine y (ContinuousLinearMap.id ℝ R3) r y

end KernelOK

theorem lower2 {f : E → F} {x A} (h : JetBoundAt 2 2 1 f x A) :
    JetBoundAt 2 1 1 f x (9 * A) := by
  have g := (h.lower 1).scale (by norm_num : (1 : ℝ) ≤ 3)
  norm_num at g
  exact g

theorem step2 [CompleteSpace F] {f : R3 → F} {x y R A}
    (hb : ∀ z, ‖z - y‖ ≤ R → JetBoundAt 2 2 1 f z A)
    (hx : ‖x - y‖ ≤ R) :
    ‖f x - (f y + fderiv ℝ f y (x - y))‖ ≤ 9 * A * ‖x - y‖ ^ 2 := by
  have hs : segment ℝ y (y + (x - y)) ⊆ Metric.closedBall y R := by
    rw [add_sub_cancel]
    exact (convex_closedBall ..).segment_subset
      (Metric.mem_closedBall_self ((norm_nonneg _).trans hx)) hx
  have h := JetBoundOn.taylor_le (k := 1) (fun z hz => lower2 (hb z (hs hz))) zero_lt_one
  simpa [taylorApprox_one] using h

/-- Local approximation with a *quadratic* gain by affine reproduction up to mass. -/
theorem KernelOK.filt_error (m : KernelOK N) [CompleteSpace E] {f : R3 → E} {r y A}
    (hr : √(negligible N) ≤ r) (hf : Continuous f)
    (hb : ∀ x, ‖x - y‖ ≤ radius N * r → JetBoundAt 2 2 1 f x A) :
    ‖filterK N r f y - f y‖ ≤ N * r ^ 2 * A := by
  have hr' : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have h := hb y (by rw [sub_self, norm_zero]; pay [m.radius_big, hr'])
  let g (x : R3) := f y + fderiv ℝ f y (x - y)
  have he : ‖filterK N r f y - (∫ x, K N x) • f y‖ ≤ 9 * A * (radius N * r) ^ 2 := by
    rw [← m.filt_affine (f y) (fderiv ℝ f y) r y,
      ← congrFun (m.filt_sub hf (show Continuous g by unfold g; fun_prop) r) y]
    exact m.filt_le hr' fun x hx => (step2 hb hx).trans
      (mul_le_mul_of_nonneg_left (by gcongr) (by pay [h.nonneg]))
  rw [norm_sub_rev, ← sub_sub_sub_cancel_right _ _ ((∫ x, K N x) • f y),
    ← one_smul ℝ (f y), smul_smul, mul_one, ← sub_smul]
  pay [he, h.norm_le, m.mass, negligible_pos (N := N), hr, m.big,
    show radius N = N ^ (0.04 : ℝ) from rfl]

end VorticityPreparation.LocalizedVorticity.Cycle

end

end OAI.MathematicalPhysics.NavierStokes
