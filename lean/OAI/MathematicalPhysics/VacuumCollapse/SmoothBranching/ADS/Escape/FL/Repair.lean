module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.FL.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# The phase correction in physical space

ADS yescape.3. Use the dyadic null decomposition on the actual metric to
solve the approximate transport correction problem.
`Pose.solve_fixes`: the formula `solve` gives the needed value,
derivative and transport bounds at every test pose (point and direction).
The next file uses this solution in the construction of corrected momenta.

Preparation:

* `perturb g`: metric perturbation localized as smooth compact scalars.
* `ric_decomp`: linear Ricci source is a controlled + quadratic term
  (`Geometry.main_bound`) plus divergence of a product-sized term
  (`Geometry.error_bound`). Uses the actual Ricci hypothesis on the box.
* `TubeControl.envelope`: one time envelope (integrable, majorizing
  squares) for all dyadic versions of tube bounds.
* `Geometry.energy_local`, `.energy_shear`: the two key spatial L²
  inputs in kernel-sample form.
* `Band` and `Zoom`: scales are isotropic dyads `rung i` frequencies
  and then transverse dyads `width k j` lengths. `Licensed.cutoff`
  controls the isotropic top tail by high wavelet cancellation and
  `Clip`. We need no estimates on the arbitrary smooth extension of
  the data: samples remain inside the box; in fact the tube bounds
  apply to samples (`Zoom.sample_tube`).

Proof of estimates:

* `Frame`, `Spot`, `Pose`: bookkeeping at a point and direction.
  The test is on a tube with time-amplitude A at the test time.
* `Pose.cooked_main`, `.cooked_error`, `.bill`: applying kernels to
  linear Ricci. `.cooked_sharp` uses the shear; thus even after paying
  for an angular derivative one has a good supremum bound.
* `Fixes`: a correction with all the estimates for a target.
  `Pose.fix_of_bill`: single-step corrections.
* Then perform two nested telescoping sums, including estimates at
  both endpoints for each sum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.FL

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

section

open RM Ultra Years Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Localization -/

section Model
open SmoothBranching.Extensions

def mid : Set E := {y | ‖y‖ < 0.000018}
theorem mid_open : IsOpen mid := isOpen_lt continuous_norm continuous_const
theorem mid_sub : mid ⊆ box :=
  fun y h ↦ (le_of_lt (show ‖y‖ < 0.000018 from h)).trans (show _ ≤ 0.00002 by norm_num)

theorem exists_crop (f : E → ℝ) :
    ∃ g : Fn, (∀ y ∈ box, ContDiffAt ℝ ∞ f y) → ∀ y ∈ mid, valAt y g = f y := by
  by_cases hf : ∀ y ∈ box, ContDiffAt ℝ ∞ f y
  swap; · exact ⟨0, fun h ↦ (hf h).elim⟩
  let b : ContDiffBump (0:E) := ⟨0.000018, 0.000019, by norm_num, by norm_num⟩
  have hm : ContDiff ℝ ∞ (fun y ↦ b y * f y) := by
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases hy : y ∈ box
    · exact b.contDiff.contDiffAt.mul (hf y hy)
    replace hy : b.rOut < ‖y‖ :=
      lt_trans (by change (0.000019 : ℝ) < 0.00002; norm_num) (lt_of_not_ge hy)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with x hx
    rw [b.zero_of_le_dist (by simpa using hx.le), zero_mul]
  refine ⟨⟨_,hm⟩, fun _ y hy ↦ ?_⟩
  change b y * f y = _
  rw [b.one_of_mem_closedBall, one_mul]
  simpa [Metric.mem_closedBall] using le_of_lt hy

def crop (f : E → ℝ) := (exists_crop f).choose

theorem val_crop {f : E → ℝ} (hf : ∀ y ∈ box, ContDiffAt ℝ ∞ f y)
    {y} (hy : y ∈ mid) : valAt y (crop f) = f y :=
  (exists_crop f).choose_spec hf y hy

theorem deriv_reflects {g : Fn} {f : E → ℝ} (h : ∀ y ∈ mid, valAt y g = f y)
    (i : I4) {y} (hy : y ∈ mid) :
    valAt y (P i • g) = pd i f y := by
  have he : g.val =ᶠ[𝓝 y] f := (mid_open.eventually_mem hy).mono h
  change pd i g.val y = pd i f y
  rw [pd, pd, he.fderiv_eq]

abbrev Mat4 := Mat 4 4
abbrev SpaceTime := E → Mat4

theorem diag_eta : ESU.eta = Matrix.diagonal sign := by
  unfold ESU.eta
  congr 1
  funext i
  cases i using Fin.cases <;> simp [sign]
  exact vecT_succ ..

theorem eta_sq : ESU.eta * ESU.eta = 1 := by
  rw [diag_eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  simp [sign]
  split <;> norm_num

theorem eta_inv : ESU.eta⁻¹ = ESU.eta := Matrix.inv_eq_right_inv eta_sq

theorem eta_det : ESU.eta.det ≠ 0 := by
  apply left_ne_zero_of_mul (b := ESU.eta.det)
  rw [← Matrix.det_mul, eta_sq, Matrix.det_one]
  norm_num

theorem abs_sum4 {f : I4 → ℝ} {r} (h : ∀ i, |f i| ≤ r) : |∑ i, f i| ≤ 4*r :=
  (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun i _ ↦ h i)).trans (by simp [I4]))

theorem entry (A : Mat4) (i j : I4) : |A i j| ≤ ‖A‖ :=
  A.norm_entry_le_entrywise_sup_norm

structure Regular (A : Mat4) : Prop where
  det : A.det ≠ 0
  size : ‖A⁻¹‖ ≤ 2

theorem regular : ∀ᶠ A in 𝓝 ESU.eta, Regular A := by
  have hl : ‖ESU.eta⁻¹‖ < 2 := by
    rw [eta_inv, diag_eta]
    apply lt_of_le_of_lt _ (show (1:ℝ) < 2 by norm_num)
    exact (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
      simp [Matrix.diagonal_apply, sign]; split_ifs <;> norm_num
  have hc := (differentiableAt_matrix_inv eta_det).continuousAt.norm
  filter_upwards [continuous_id.matrix_det.continuousAt.eventually_ne eta_det,
    hc.eventually (gt_mem_nhds hl)] with A hA h
  exact ⟨hA, le_of_lt h⟩

theorem Regular.err {A} (h : Regular A) (i j : I4) :
    |A⁻¹ i j - ESU.eta i j| ≤ 8 * ‖A - ESU.eta‖ := by
  have he : A⁻¹ - ESU.eta = -(A⁻¹ * (A - ESU.eta) * ESU.eta) := by
    rw [mul_sub, sub_mul, mul_assoc _ ESU.eta, eta_sq,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det)]
    simp
  rw [← Matrix.sub_apply, he, Matrix.neg_apply, abs_neg]
  let D := A - ESU.eta
  change |(_ * D * ESU.eta) i j| ≤ 8 * ‖D‖
  rw [diag_eta, Matrix.mul_diagonal, abs_mul, show |sign j|=1 by unfold sign; split <;> norm_num,
    mul_one, Matrix.mul_apply, show 8*‖D‖=4*(2*‖D‖) by ring]
  exact abs_sum4 fun k ↦ by
    rw [abs_mul]
    exact mul_le_mul ((entry _ _ _).trans h.size) (entry ..) (abs_nonneg _) (by norm_num)

/-! ## Linear Ricci identity -/

def linear (h : Form Fn) (k i j : I4) : Fn :=
  alg (sign k) • (P i • h j k + P j • h i k - P k • h i j)

theorem ric_linear (h : Form Fn) (hs : ∀ i j, h i j = h j i) (i j : I4) :
    ric P h i j = -(∑ k, (P k • linear h k j i - P j • linear h k k i)) := by
  have tr : pair h traceQ = ∑ k, alg (sign k) • h k k := by
    simp [pair_def, traceQ, ite_smul]
  simp only [ric, dotProduct, tr, Finset.smul_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [linear, sharp]
  rw [hs k j, hs j i, hs k i]
  module

/-! ## Applied to the metric -/

def perturb (g : SpaceTime) : Form Fn := fun i j ↦
  crop (fun y ↦ (g y - ESU.eta) (min i j) (max i j))

theorem perturb_symm (g : SpaceTime) (i j) :
    perturb g i j = perturb g j i := by simp only [perturb, min_comm, max_comm]

def actual (g : SpaceTime) (k i j : I4) :=
  (2:ℝ) • crop (fun y ↦ Coord.christ g y k i j)

def errorChrist (g : SpaceTime) (k i j : I4) :=
  actual g k i j - linear (perturb g) k i j

def mainRic (g : SpaceTime) (i j : I4) :=
  -(∑ k, (P k • actual g k j i - P j • actual g k k i))

theorem ric_decomp (g : SpaceTime) (i j : I4) :
    ric P (perturb g) i j = mainRic g i j +
      ∑ k, (P k • errorChrist g k j i - P j • errorChrist g k k i) := by
  rw [ric_linear _ (perturb_symm g)]
  simp only [mainRic, errorChrist, smul_sub, Finset.sum_sub_distrib]
  abel

structure Geometry (g : SpaceTime) : Prop where
  smooth : ∀ y ∈ box, ContDiffAt ℝ ∞ g y
  symm : ∀ y ∈ box, (g y)ᵀ = g y
  reg : ∀ y ∈ box, Regular (g y)

theorem grad_entry (g : SpaceTime) (y : E) (i j k : I4) :
    |grad g y i j k| ≤ ‖grad g y‖ :=
  (entry _ _ _).trans (norm_le_pi_norm _ _)

namespace Geometry

variable {g : SpaceTime} (h : Geometry g) {y : E}
include h

theorem cd_grad (hy : y ∈ box) : ContDiffAt ℝ ∞ (grad g) y :=
  contDiffAt_pi.mpr fun i ↦ (h.smooth y hy).pd i (by simp)

theorem cd_christ (hy : y ∈ box) : ContDiffAt ℝ ∞ (Coord.christ g) y := by
  have p (i j k : I4) : ContDiffAt ℝ ∞ (fun z ↦ pd i g z j k) y :=
    ((h.smooth y hy).pd i (by simp)).matrix_elem j k
  refine contDiffAt_pi.mpr fun k ↦ contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦ ?_)
  exact (((h.smooth y hy).matrix_inv (h.reg y hy).det).matrix_elem k l).mul
    (((p _ _ _).add (p _ _ _)).sub (p _ _ _))

theorem val_perturb (hy : y ∈ mid) (i j) :
    valAt y (perturb g i j) = (g y - ESU.eta) i j := by
  rw [perturb, val_crop _ hy]
  · rcases le_total i j with hi|hj
    · rw [min_eq_left hi, max_eq_right hi]
    · have he : (g y - ESU.eta).IsSymm :=
        (show (g y).IsSymm from h.symm _ (mid_sub hy)).sub (Matrix.isSymm_diagonal _)
      rw [min_eq_right hj, max_eq_left hj]
      exact he.apply i j
  · exact fun z hz ↦ ((h.smooth z hz).sub contDiffAt_const).matrix_elem _ _

theorem pd_perturb (hy : y ∈ mid) (k i j) :
    valAt y (P k • perturb g i j) = grad g y k i j := by
  rw [deriv_reflects (fun _ hy ↦ h.val_perturb hy i j) k hy, pd_matrix_elem, pd_sub_const]
  · rfl
  exact ((h.smooth _ (mid_sub hy)).differentiableAt (by simp)).sub_const _

theorem val_christ (hy : y ∈ mid) (k i j : I4) :
    valAt y (crop (fun z ↦ Coord.christ g z k i j)) = Coord.christ g y k i j :=
  val_crop (fun _ hy ↦ contDiffAt_pi.mp
    (contDiffAt_pi.mp (contDiffAt_pi.mp (h.cd_christ hy) k) i) j) hy

theorem pd_actual (hy : y ∈ mid) (p k i j : I4) :
    valAt y (P p • actual g k i j) = 2 * pd p (Coord.christ g) y k i j := by
  have d := (h.cd_christ (mid_sub hy)).differentiableAt (by simp)
  have a := differentiableAt_pi.mp d k
  have b := differentiableAt_pi.mp a i
  rw [actual, smul_comm, map_smul,
    deriv_reflects (fun _ hy ↦ h.val_christ hy k i j) p hy,
    pd_apply b, pd_apply a, pd_apply d, smul_eq_mul]

def stripe (g : SpaceTime) (y : E) (i j l : I4) :=
  grad g y i j l + grad g y j i l - grad g y l i j

omit h in
theorem stripe_bound (i j l) : |stripe g y i j l| ≤ 3*‖grad g y‖ :=
  (abs_sub _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add (grad_entry ..) (grad_entry ..)))
      (grad_entry ..)).trans (le_of_eq (by ring)))

theorem christ_bound (hy : y ∈ box) (k i j) :
    |Coord.christ g y k i j| ≤ 12*‖grad g y‖ := by
  have hs : |∑ l, (g y)⁻¹ k l * stripe g y i j l| ≤ 4*(2*(3*‖grad g y‖)) :=
    abs_sum4 fun l ↦ by
      rw [abs_mul]
      exact mul_le_mul ((entry _ _ _).trans (h.reg y hy).size)
        (stripe_bound i j l) (abs_nonneg _) (by norm_num)
  rw [Coord.christ, abs_mul, abs_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_of_eq (by ring))

theorem error_bound (hy : y ∈ mid) (k i j) :
    |valAt y (errorChrist g k i j)| ≤ 96 * ‖g y - ESU.eta‖ * ‖grad g y‖ := by
  have hl : valAt y (linear (perturb g) k i j) = ∑ l, ESU.eta k l * stripe g y i j l := by
    rw [linear, alg, IsScalarTower.algebraMap_smul, map_smul, map_sub, map_add,
      h.pd_perturb hy, h.pd_perturb hy, h.pd_perturb hy, diag_eta]
    simp [Matrix.diagonal_apply, stripe]
  have ha : valAt y (actual g k i j) = ∑ l, (g y)⁻¹ k l * stripe g y i j l := by
    rw [actual, map_smul, h.val_christ hy, Coord.christ, smul_eq_mul, mul_inv_cancel_left₀]
    · rfl
    norm_num
  rw [errorChrist, map_sub, ha, hl, ← Finset.sum_sub_distrib]
  refine (abs_sum4 (r := 8 * ‖g y - ESU.eta‖ * (3*‖grad g y‖)) (fun l ↦ ?_)).trans
    (le_of_eq (by ring))
  rw [← sub_mul, abs_mul]
  exact mul_le_mul ((h.reg y (mid_sub hy)).err k l) (stripe_bound i j l)
    (abs_nonneg _) (by positivity)

def pairΓ (g : SpaceTime) (y : E) (i j k a : I4) :=
  Coord.christ g y k k a * Coord.christ g y a j i -
    Coord.christ g y k j a * Coord.christ g y a k i

theorem val_main (hy : y ∈ mid) (i j) :
    valAt y (mainRic g i j) = 2*((∑ k, ∑ a, pairΓ g y i j k a) - Coord.ricci g y i j) := by
  rw [mainRic, map_neg, map_sum, Coord.ricci, Matrix.of_apply,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Coord.riemannUp, map_sub, h.pd_actual hy, h.pd_actual hy]
  unfold pairΓ
  ring

theorem main_bound (hy : y ∈ mid) (i j) :
    |valAt y (mainRic g i j)| ≤ 9216 * ‖grad g y‖^2 + 2 * ‖Coord.ricci g y‖ := by
  let R := 12*‖grad g y‖
  have prod (i j k p q r) :
      |Coord.christ g y i j k * Coord.christ g y p q r| ≤ R * R := by
    rw [abs_mul]
    exact mul_le_mul (h.christ_bound (mid_sub hy) i j k) (h.christ_bound (mid_sub hy) p q r)
      (abs_nonneg _) (by unfold R; positivity)
  have hs : |∑ k, ∑ a, pairΓ g y i j k a| ≤ 4*(4*(R*R+R*R)) :=
    abs_sum4 fun k ↦ abs_sum4 fun a ↦
      (abs_sub ..).trans (add_le_add (prod ..) (prod ..))
  rw [h.val_main hy, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hs (entry ..)))
    (show (0:ℝ) ≤ 2 by norm_num)).trans (le_of_eq (by unfold R; ring))

end Geometry

/-! ## Target and fine cutoff -/

theorem plus_norm {e} (he : rad e = 1) : ‖plus e‖ ≤ 1 := by
  simpa [plus, norm_tx] using (norm_le_rad e).trans he.le

def testGrad (e : Sp) (i : I4) : Gradient →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun f ↦ plus e ⬝ᵥ ((f i) *ᵥ plus e)
    map_add' := by simp [Matrix.add_mulVec, dotProduct_add]
    map_smul' := by simp [Matrix.smul_mulVec, dotProduct_smul] }

theorem test_formula (e : Sp) (i) (f) :
    testGrad e i f = ∑ j, ∑ k, plus e j * plus e k * f i j k := by
  change plus e ⬝ᵥ ((f i) *ᵥ plus e) = _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem test_bound {e} (he : rad e = 1) (i) (f) :
    |testGrad e i f| ≤ 16*‖f‖ := by
  rw [test_formula, show 16*‖f‖=4*(4*‖f‖) by ring]
  have hn j : |plus e j| ≤ 1 := (norm_le_pi_norm _ _).trans (plus_norm he)
  refine abs_sum4 fun j ↦ abs_sum4 fun k ↦ ?_
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (hn j)).trans (hn k))).trans
    ((entry _ _ _).trans (norm_le_pi_norm _ _))

variable {g : SpaceTime} {y : E}

theorem Geometry.val_target (h : Geometry g) (hy : y ∈ mid) (e i) :
    valAt y (target (perturb g) e i) = testGrad e i (grad g y) := by
  simp only [target, pair_def, test_formula, Finset.smul_sum, map_sum,
    nnForm, tensor, Sym.n, ← map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_comm, alg, IsScalarTower.algebraMap_smul, map_smul, h.pd_perturb hy, smul_eq_mul]

theorem Geometry.blur_close (h : Geometry g) {j : ℕ} (W : Wavelet j)
    {c : E → Gradient} {ε M : ℝ}
    (hc : ∀ z ∈ box, ContDiffAt ℝ ∞ c z)
    (hn : ∀ z ∈ box, ‖grad g z - c z‖ ≤ ε)
    (hj : ∀ z ∈ box, ‖iteratedFDeriv ℝ (2*j) c z‖ ≤ M)
    {r : ℝ} (hr : 0 ≤ r) (hb : Metric.closedBall y r ⊆ mid)
    {e} (he : rad e = 1) (i) :
    |valAt y (blur W (perturb g) e i r - target (perturb g) e i)| ≤
      (cost W.k * (16*ε) + 16*ε) + W.c * r^(2*j) * (16*M) := by
  let f := crop (fun z ↦ testGrad e i (c z))
  have hv (z) (hz : z ∈ mid) : valAt z f = testGrad e i (c z) :=
    val_crop (fun z hz ↦ (testGrad e i).contDiff.comp_contDiffAt z (hc z hz)) hz
  have hd (z) (hz : z ∈ mid) :
      |valAt z (target (perturb g) e i - f)| ≤ 16*ε := by
    rw [map_sub, h.val_target hz, hv z hz, ← map_sub]
    exact (test_bound he _ _).trans (by gcongr; exact hn _ (mid_sub hz))
  let S := C (r • (1:Map4)) W.k
  have eq (a : Fn) : S • a - a =
      (S • (a-f) - (a-f)) + (S - 1) • f := by module
  rw [blur, eq, map_add]
  refine (abs_add_le ..).trans (add_le_add ?_ (W.cutoff f y r _ hr ?_))
  · rw [map_sub]
    refine (abs_sub ..).trans (add_le_add (C_bound fun u hu ↦ hd _ (hb ?_))
      (hd y (hb (Metric.mem_closedBall_self hr))))
    simp [norm_smul, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr (by simpa [cube] using hu)
  · intro z hz l hl
    replace hz := hb hz
    have eq : f.val =ᶠ[𝓝 z] fun z ↦ testGrad e i (c z) :=
      (mid_open.eventually_mem hz).mono hv
    have cd : ContDiffAt ℝ l.length c z := (hc z (mid_sub hz)).of_le (by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top)
    rw [eq.pds_eq, pds_clm_comp _ cd]
    exact (test_bound he _ _).trans (by
      gcongr; exact (norm_pds_le cd).trans (by rw [hl]; exact hj z (mid_sub hz)))

/-! ## One time envelope pays all scales -/

theorem area_sq {X G : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup G]
    {f : X → G} (hf : AEStronglyMeasurable f μ) :
    ∫ x, ‖f x‖^2 ∂μ = lpNorm f 2 μ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]

abbrev TimeFn := ℝ → ℝ

structure Account (f : TimeFn) (m : ℝ) : Prop where
  nn : ∀ t, 0 ≤ f t
  int : Integrable f
  mass : ∫ t, f t ≤ m

theorem Account.add {f g : TimeFn} {m n : ℝ} (hf : Account f m) (hg : Account g n) :
    Account (fun t ↦ f t + g t) (m+n) :=
  ⟨fun t ↦ add_nonneg (hf.nn t) (hg.nn t), hf.int.add hg.int,
    by rw [integral_add hf.int hg.int]; exact add_le_add hf.mass hg.mass⟩

theorem Account.spread {f : TimeFn} {m : ℝ} (hf : Account f m) (S : Finset ℝ) :
    Account (spread S f) ((1 + S.card * volume.real spanT)*m) :=
  ⟨fun t ↦ (hf.nn t).trans (le_spread S hf.nn t), (spread_ok S hf.int).1,
    by rw [(spread_ok S hf.int).2]; gcongr; exact hf.mass⟩

def timeOne : TimeFn := spanT.indicator fun _ ↦ 1

theorem timeOne_ok : Account timeOne (volume.real spanT) := by
  unfold timeOne
  refine ⟨indicator_nonneg (fun _ _ ↦ zero_le_one), ?_, ?_⟩
  · exact (integrable_indicator_iff span_compact.measurableSet).mpr
      (integrableOn_const span_compact.measure_lt_top.ne)
  · rw [integral_indicator span_compact.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

theorem Peaks.account {S : Set E} {cost c} (h : Peaks S cost c) (hc : 0 < c) :
    ∃ f : TimeFn, Account f 1 ∧ ∀ y ∈ S, ∀ a : ℝ, f (y 0) ≤ a → cost y ≤ c * √a := by
  obtain ⟨b,hm,hi,hd⟩ := h
  refine ⟨fun t ↦ ‖b t‖^2 / c^2, ⟨fun t ↦ by positivity, ?_, ?_⟩, fun y hy a ha ↦ ?_⟩
  · have : Integrable (fun t ↦ ‖b t‖^2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hm.integrable_norm_rpow (by norm_num) (by norm_num)
    exact this.div_const _
  · rw [integral_div, area_sq hm.aestronglyMeasurable, div_le_one (by positivity)]
    exact pow_le_pow_left₀ lpNorm_nonneg hi _
  · apply (hd y hy).trans
    simp only [← div_pow] at ha
    rw [← div_le_iff₀' hc]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hc.le).trans (Real.le_sqrt_of_sq_le ha)

variable [Request] [Design] [Moment]

def low := N ^ (0.25 : ℝ)

variable {Λ : ℝ} {X : ℝ → Sp} {S : Finset ℝ}

theorem cell_account (h : TubeControl Λ g X) (hε : 0 < tolerance) (hlo : 0 < low)
    (S : Finset ℝ) :
    ∃ f : TimeFn, Account f S.card ∧ ∀ k ∈ S, low ≤ k → k ≤ Λ →
      ∀ y ∈ tube X, ∀ a, f (y 0) ≤ a →
        rms (tube X) (grad g) k y ≤ tolerance * √k * √a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, ⟨by simp, by simp, by simp⟩, by simp⟩
  | @insert k S hk ih =>
    obtain ⟨f,hf,hb⟩ := ih
    rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
    by_cases hkl : low ≤ k ∧ k ≤ Λ
    · have kp := hlo.trans_le hkl.1
      obtain ⟨d,hd,hc⟩ := (h.cells k hkl.1 hkl.2).account (by positivity)
      refine ⟨_,hf.add hd, fun k' h' h₁ h₂ y hy a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp h' with rfl|hm
      · exact hc y hy a ((le_add_of_nonneg_left (hf.nn _)).trans ha)
      · exact hb k' hm h₁ h₂ y hy a ((le_add_of_nonneg_right (hd.nn _)).trans ha)
    · refine ⟨f,⟨hf.nn, hf.int, hf.mass.trans (le_add_of_nonneg_right zero_le_one)⟩,
        fun k' h' h₁ h₂ ↦ ?_⟩
      rcases Finset.mem_insert.mp h' with rfl|hm
      · exact (hkl ⟨h₁,h₂⟩).elim
      · exact hb k' hm h₁ h₂

structure Envelope (Λ : ℝ) (g : SpaceTime) (X : ℝ → Sp) (S : Finset ℝ)
    (f : TimeFn) : Prop where
  acct : Account f (volume.real spanT + 1 + 1 + S.card)
  one : ∀ t ∈ spanT, 1 ≤ f t
  val : ∀ y ∈ tube X, ‖g y - ESU.eta‖ ≤ (tolerance / √Λ) * √(f (y 0))
  first : ∀ y ∈ tube X, ‖grad g y‖ ≤ (tolerance * √Λ) * √(f (y 0))
  cell : ∀ k ∈ S, low ≤ k → k ≤ Λ → ∀ y ∈ tube X,
    rms (tube X) (grad g) k y ≤ tolerance * √k * √(f (y 0))

theorem TubeControl.envelope (h : TubeControl Λ g X) (hε : 0 < tolerance) (hlo : 0 < low)
    (hΛ : 0 < Λ) (S : Finset ℝ) :
    ∃ f, Envelope Λ g X S f := by
  obtain ⟨a,ha,hv⟩ := h.val.account (by positivity)
  obtain ⟨b,hb,hd⟩ := h.first.account (by positivity)
  obtain ⟨c,hc,hr⟩ := cell_account h hε hlo S
  let f t := timeOne t + a t + b t + c t
  have keys t : timeOne t ≤ f t ∧ a t ≤ f t ∧ b t ≤ f t ∧ c t ≤ f t := by
    unfold f
    have := timeOne_ok.nn t
    have := ha.nn t
    have := hb.nn t
    have := hc.nn t
    constructor
    · exact ((le_add_of_nonneg_right (ha.nn t)).trans (le_add_of_nonneg_right (hb.nn t))).trans
        (le_add_of_nonneg_right (hc.nn t))
    constructor
    · exact ((le_add_of_nonneg_left (timeOne_ok.nn t)).trans
        (le_add_of_nonneg_right (hb.nn t))).trans (le_add_of_nonneg_right (hc.nn t))
    exact ⟨(le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right this),
      le_add_of_nonneg_left (by positivity)⟩
  exact ⟨f, ((timeOne_ok.add ha).add hb).add hc,
    fun t ht ↦ by simpa [timeOne, ht] using (keys t).1,
    fun y hy ↦ hv y hy _ (keys _).2.1,
    fun y hy ↦ hd y hy _ (keys _).2.2.1,
    fun k hk lo hi y hy ↦ hr k hk lo hi y hy _ (keys _).2.2.2⟩

/-! ## Slice estimates -/

omit [Request] [Design] [Moment] in
theorem tx_vec (t : ℝ) (x : Sp) : vecT t x = tx t x := by
  ext i
  cases i using Fin.cases
  · rw [tx_zero, vecT_zero]
  rw [tx_succ, vecT_succ]

omit [Request] [Design] [Moment] in
theorem space_sp (y : E) : space y = sp y := rfl

theorem slice_compact (X : ℝ → Sp) (t : ℝ) : IsCompact (slice (tube X) t) := by
  have eq : slice (tube X) t =
      Metric.closedBall (X t) (N ^ (-0.01 : ℝ)) ∩ {x | ‖tx t x‖ ≤ 0.00002} := by
    ext x
    simp only [slice, tube, box, mem_ofPred_eq, mem_inter_iff,
      Metric.mem_closedBall, dist_eq_norm, tx_vec, space_sp, tx_zero, sp_tx, and_comm]
  rw [eq]
  exact (isCompact_closedBall ..).inter_right
    (isClosed_le (continuous_const.tx continuous_id).norm continuous_const)

theorem Geometry.area_smaller (h : Geometry g) {t : ℝ} {A B : Set Sp} (hc : IsCompact B)
    (hs : B ⊆ slice (tube X) t) (hA : A ⊆ B) :
    (∫ x in A, ‖grad g (tx t x)‖^2) ≤
      lpNorm (fun x ↦ grad g (vecT t x)) 2 (volume.restrict B) ^ 2 := by
  have cont : ContinuousOn (fun x ↦ grad g (tx t x)) B := by
    refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    have hx' : tx t x ∈ box := by rw [← tx_vec]; exact (hs hx).1
    have ht : Continuous (fun x : Sp ↦ tx t x) := continuous_const.tx continuous_id
    exact (h.cd_grad hx').continuousAt.comp ht.continuousAt
  simp only [tx_vec]
  rw [← area_sq (cont.aestronglyMeasurable hc.measurableSet)]
  exact setIntegral_mono_set ((cont.norm.pow 2).integrableOn_compact hc)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hA)

def samples (k r d : ℝ) (p : Both) (z : E) (s : ℝ) (x : Sp) :=
  sample k r d p.2 p.1 z (tx s x)

variable {k r d s : ℝ} {p : Both} {z : E}

theorem samples_slice
    (h : ∀ x ∈ block, samples k r d p z s x ∈ tube X) :
    sampleSpace k r d p.2 p.1 z s '' block ⊆ slice (tube X) (p.1 0 - k⁻¹*s) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [slice, mem_ofPred, tx_vec, ← sample_tx]
  exact h x hx

omit [Request] [Design] [Moment] in
theorem samples_cont : Continuous (samples k r d p z s) := by
  unfold samples sample
  have : Continuous (tx s : Sp → E) := continuous_const.tx continuous_id
  fun_prop

def energy (g : SpaceTime) (k r d : ℝ) (p : Both) (z : E) (s : ℝ) :=
  ∫ x in block, ‖grad g (samples k r d p z s x)‖^2

theorem Geometry.energy_shear (h : Geometry g) (hk : 0 < k) (hr : 0 ≤ r) (he : rad p.2 = 1)
    (hc : TubeControl Λ g X)
    (hs : ∀ x ∈ block, samples k r 1 p z s x ∈ tube X) :
    energy g k r 1 p z s ≤ k^3 / (1 + k*r)^2 * (tolerance / √Λ)^2 := by
  unfold energy samples
  rw [sample_integral hk hr zero_le_one (by rw [← rad_sq, he, one_pow])
    _ _ _ (fun y ↦ ‖grad g y‖^2), mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (h.area_smaller (slice_compact ..) Subset.rfl (samples_slice hs)).trans
    (pow_le_pow_left₀ lpNorm_nonneg (hc.area _) _)

theorem Geometry.energy_cell (h : Geometry g) (hk : 0 < k) (hr : 0 ≤ r) (he : rad p.2 = 1)
    (hs : ∀ x ∈ block, samples k r 0 p z s x ∈ tube X) :
    energy g k r 0 p z s ≤ rms (tube X) (grad g) k (samples k r 0 p z s 0)^2 := by
  let t := p.1 0 - k⁻¹*s
  let σ := sampleSpace k r 0 p.2 p.1 z s
  have sub : σ '' block ⊆ Metric.closedBall (σ 0) k⁻¹ := by
    rintro _ ⟨x,hx,rfl⟩
    unfold σ
    rw [Metric.mem_closedBall, sample_affine, stretch_apply]
    simpa [norm_smul, abs_of_pos hk] using
      mul_le_of_le_one_right (show 0 ≤ k⁻¹ by positivity) (show ‖x‖ ≤ 1 by simpa [block] using hx)
  have hpow : (k ^ (1.5:ℝ))^2 = k^3 := by
    rw [← Real.rpow_mul_natCast hk.le, show 1.5 * (↑(2:ℕ) : ℝ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  unfold energy samples
  rw [sample_integral hk hr le_rfl (by rw [← rad_sq, he, one_pow])
    _ _ _ (fun y ↦ ‖grad g y‖^2), mul_zero, add_zero, one_pow, div_one,
    sample_tx, rms, space_sp, sp_tx, tx_zero, mul_pow, hpow]
  exact mul_le_mul_of_nonneg_left (h.area_smaller
    ((slice_compact X t).inter_right Metric.isClosed_closedBall)
    inter_subset_left (subset_inter (samples_slice hs) sub)) (by positivity)

omit [Request] [Design] [Moment] in
theorem samples_time {x} :
    samples k r d p z s x 0 = p.1 0 - k⁻¹*s := by simp [samples, sample_time]

theorem Geometry.energy_local (h : Geometry g) (hk : 0 < k) (hr : 0 ≤ r) (he : rad p.2 = 1)
    (hs : ∀ x ∈ block, samples k r 0 p z s x ∈ tube X) {f : TimeFn}
    (hf : Envelope Λ g X S f) (hε : 0 < tolerance)
    (hm : k ∈ S) (hl : low ≤ k) :
    energy g k r 0 p z s ≤
      (tolerance * √k * √(f (p.1 0 - k⁻¹*s)))^2 * (1 + volume.real block) := by
  rcases le_total k Λ with hi|hi
  · have hc := hf.cell k hm hl hi _ (hs 0 (by simp [block]))
    rw [samples_time] at hc
    exact ((h.energy_cell hk hr he hs).trans
      (pow_le_pow_left₀ (by unfold rms; exact mul_nonneg (by positivity) lpNorm_nonneg)
        hc 2)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
    apply le_trans (le_abs_self _)
    rw [energy, ← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const block_compact.measure_lt_top
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hd := hf.first _ (hs x hx)
    rw [samples_time] at hd
    exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (by gcongr)) _

omit [Request] [Design] [Moment] in
theorem Geometry.energy_int (h : Geometry g)
    (hs : ∀ x ∈ block, samples k r d p z s x ∈ mid) :
    IntegrableOn (fun x ↦ ‖grad g (samples k r d p z s x)‖^2) block :=
  ContinuousOn.integrableOn_compact block_compact (fun x hx ↦
    (((h.cd_grad (mid_sub (hs x hx))).continuousAt.comp samples_cont.continuousAt
      ).norm.pow 2).continuousWithinAt)

omit [Request] [Design] [Moment] in
theorem Geometry.grad_sample (h : Geometry g)
    (hs : ∀ x ∈ block, samples k r d p z s x ∈ mid) (a i j) :
    (∫ x in block, (valAt (samples k r d p z s x) (P a • perturb g i j))^2) ≤
      energy g k r d p z s := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h.energy_int hs) ?_
  filter_upwards [ae_restrict_mem block_compact.measurableSet] with x hx
  rw [h.pd_perturb (hs x hx), Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (grad_entry ..) _

theorem Geometry.bill_main (h : Geometry g) (hc : Input Λ g)
    (hs : ∀ x ∈ block, samples k r d p z s x ∈ mid) (i j) :
    |billSlice (mainRic g i j) k r d p z s| ≤
      9216 * energy g k r d p z s + volume.real block * (2 * tolerance) := by
  have a := (h.energy_int hs).const_mul 9216
  have b : IntegrableOn (fun _ : Sp ↦ 2 * tolerance) block :=
    integrableOn_const block_compact.measure_lt_top.ne
  rw [energy, ← integral_const_mul, ← smul_eq_mul (volume.real block), ← setIntegral_const,
    ← integral_add a b, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (a.add b) ?_
  filter_upwards [ae_restrict_mem block_compact.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_abs]
  exact (h.main_bound (hs x hx) i j).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hc.ricci _ (mid_sub (hs x hx))) (by norm_num)))

end Model

/-! ## The scale ladders -/

theorem exists_doublings (x : ℝ) : ∃ n : ℕ, 1 ≤ x → x ≤ 2^n ∧ 2^n ≤ 2*x := by
  by_cases hx : 1 ≤ x
  swap; · exact ⟨0, fun h ↦ (hx h).elim⟩
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  exact ⟨n+1, fun _ ↦ ⟨hu.le, (pow_succ' (2:ℝ) n).le.trans (by gcongr)⟩⟩

def doublings (x : ℝ) := (exists_doublings x).choose
def two (n : ℕ) : ℝ := 2^n
theorem two_doublings {x : ℝ} (hx : 1 ≤ x) :
    x ≤ two (doublings x) ∧ two (doublings x) ≤ 2*x :=
  (exists_doublings x).choose_spec hx

theorem one_two (i) : 1 ≤ two i := one_le_pow₀ (by norm_num)
theorem two_mono {i j} (h : i ≤ j) : two i ≤ two j :=
  pow_le_pow_right₀ (by norm_num) h

def nr (k : ℝ) := doublings (k^4)
def width (k : ℝ) (i : ℕ) := k ^ (-0.7 : ℝ) / two i

theorem width_succ (k i) : 2 * width k (i+1) = width k i := by
  simp [width, two, pow_succ, div_eq_mul_inv]
  ring

variable [Request] [Design]

section
variable [Moment]

theorem tolerance_pos : 0 < tolerance := Real.rpow_pos_of_pos N_pos _
theorem low_pos : 0 < low := Real.rpow_pos_of_pos N_pos _

def high (Λ : ℝ) := Λ * N ^ (2*kap)
def nk (Λ : ℝ) := doublings (high Λ / low)
def rung (i : ℕ) := low * two i
def highest (Λ : ℝ) := rung (nk Λ)
def rungs (Λ : ℝ) := (Finset.range (nk Λ + 1)).image rung

theorem rung_zero : rung 0 = low := by simp [rung, two]

theorem rung_mem {i : ℕ} {Λ} (hi : i ≤ nk Λ) : rung i ∈ rungs Λ :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem rung_range {Λ k} (hk : k ∈ rungs Λ) :
    low ≤ k ∧ k ≤ highest Λ := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  exact ⟨le_mul_of_one_le_right low_pos.le (one_two i),
    mul_le_mul_of_nonneg_left (two_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      low_pos.le⟩

theorem rung_succ (i) : 2 * (rung (i+1))⁻¹ = (rung i)⁻¹ := by
  simp [rung, two, pow_succ]
  ring

end

theorem kap_small : kap ≤ 0.01 := by
  have ha : (100:ℕ) ≤ 2 ^ 4096 :=
    (show 100 ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hb : (100:ℕ) ≤ c 183 :=
    ha.trans ((Slot.base_step _).le.trans (c_start (by decide)))
  have hc : (100:ℝ) ≤ (c 183 : ℝ) := by exact_mod_cast hb
  exact (one_div_le_one_div_of_le (by norm_num) hc).trans (by norm_num)

variable [Scene]

theorem faint_coarse : faint ≤ coarse := Budget.subpow_le_poly ..

theorem mPos : Ev (0 < m) := .of_forall m_pos
theorem NPos : Ev (0 < N) := .of_forall N_pos
theorem tolPos : Ev (0 < tolerance) := .of_forall tolerance_pos
theorem lowPos : Ev (0 < low) := .of_forall low_pos

theorem mHuge : Huge 0 m⁻¹ := by
  have h : Ev (m < d) := .of_forall (m_lt_M.trans (M_lt_h.trans h_lt_d))
  intro x hx
  obtain ⟨a,ha⟩ := std_zero_iff.mp hx
  ugrow [ha, h, mPos, d_small]

theorem N_pow (r : ℝ) : Ev (N ^ r = m⁻¹ ^ (alpha*r)) :=
  .of_forall (by intro; rw [N, Real.inv_rpow m_pos.le, ← Real.rpow_neg m_pos.le,
    ← Real.rpow_mul m_pos.le, neg_mul])

theorem pow_fast {r : ℝ} (hr : 0 < r) : 1 ≺[faint] N ^ r := by
  ugrow [mHuge.one_strict_rpow (.const (alpha*r)) (.of_forall (mul_pos alpha_pos hr)), N_pow r]

theorem N_fast : 1 ≺[faint] N := by simpa using pow_fast zero_lt_one

theorem pow_slow (r : ℝ) : N ^ r ≐[coarse] 1 := by
  ugrow [mHuge.same_poly_rpow (.const (alpha*r)), N_pow r]

theorem N_slow : N ≐[coarse] 1 := by simpa using pow_slow 1

theorem kap_fast : 1 ≺[faint] N ^ kap := pow_fast kap_pos

theorem tol_fast : tolerance ≺[faint] 1 := by unfold tolerance; ugrow [kap_fast,NPos]
theorem low_fast : 1 ≺[faint] low := by unfold low; ugrow [N_fast,NPos]
theorem N_one : Ev (1 ≤ N) := by ugrow [NPos,N_fast]

theorem kap_power : Ev (N ^ kap ≤ N ^ (0.01:ℝ)) :=
  N_one.mono fun h ↦ Real.rpow_le_rpow_of_exponent_le h kap_small

theorem count_faint {i : Hy ℕ} (h : two i ≲[coarse] 1) :
    ↑i ≲[faint] 1 := by
  obtain ⟨a,ha,hb⟩ := mHuge.poly_ok_iff.mp (coarse.bound_one.mp h)
  obtain ⟨b,he⟩ := std_zero_iff.mp ha
  have hp : Ev ((i:ℝ)*Real.log 2 ≤ b * Real.log m⁻¹) := by
    filter_upwards [hb,he] with u hb he
    rw [he] at hb
    rw [← Real.log_pow, ← Real.log_rpow (inv_pos.mpr m_pos)]
    exact Real.log_le_log (by positivity) ((le_abs_self _).trans hb)
  have hi : Ev (0 ≤ (i:ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [hp, hi, mHuge.log_subpow, Real.log_pos (by norm_num : (1:ℝ) < 2)]

theorem count_double {x : Hy ℝ} (hx : Ev (1 ≤ x)) (h : x ≲[coarse] 1) :
    ↑(doublings x) ≲[faint] 1 := by
  have e : Ev (x ≤ two (doublings x) ∧ two (doublings x) ≤ 2*x) := hx.mono two_doublings
  apply count_faint
  ugrow [hx, h, e]

variable {Λ k : Hy ℝ} {g : Hy SpaceTime}

namespace Licensed

variable (h : Licensed Λ g)
include h

theorem fast : 1 ≺[faint] Λ := by ugrow [h.lower,N_fast,NPos]
theorem positive : Ev (0 < Λ) := by ugrow [h.lower,NPos]
theorem slow : Λ ≐[coarse] 1 := by ugrow [h.fast,h.upper,faint_coarse]

theorem high_one : Ev (1 ≤ high Λ / low) := by
  unfold high low
  ugrow [h.lower,NPos,N_one,kap_fast]

theorem nk_count : ↑(nk Λ) ≲[faint] 1 := by
  apply count_double h.high_one
  unfold high low
  ugrow [pow_slow (2*kap), pow_slow 0.25, h.upper]

theorem rungs_count : ↑(rungs Λ).card ≲[faint] 1 := by
  have le : Ev (0 ≤ ((rungs Λ).card:ℝ) ∧ ((rungs Λ).card:ℝ) ≤ (nk Λ:ℝ)+1) := by
    refine Ev.of_forall ⟨Nat.cast_nonneg _,?_⟩
    exact_mod_cast (show (rungs Λ).card ≤ nk Λ + 1 from
      Finset.card_image_le.trans (Finset.card_range _).le)
  ugrow [h.nk_count, le]

theorem high_range : Ev (high Λ ≤ highest Λ ∧ highest Λ ≤ 2 * high Λ) := by
  have e : Ev (high Λ / low ≤ two (nk Λ) ∧ two (nk Λ) ≤ 2 * (high Λ / low)) :=
    h.high_one.mono two_doublings
  unfold highest rung
  ugrow [e, lowPos, h.high_one]

end Licensed

structure Band (Λ k : Hy ℝ) : Prop where
  mem : Ev (k ∈ rungs Λ)
  low : Ev (N ^ (0.25 : ℝ) ≤ k)
  high : Ev (k ≤ 2 * (Λ * N ^ (2*kap)))
  slow : k ≐[coarse] 1

theorem Licensed.band_of_mem (h : Licensed Λ g) (hk : Ev (k ∈ rungs Λ)) :
    Band Λ k := by
  have lo : Ev (N ^ (0.25 : ℝ) ≤ k) := hk.mono fun hk ↦ (rung_range hk).1
  have hi : Ev (k ≤ 2 * (Λ * N ^ (2*kap))) :=
    (hk.and h.high_range).mono fun a ↦ (rung_range a.1).2.trans a.2.2
  refine ⟨hk,lo,hi,?_⟩
  ugrow [lo,hi,N_one,h.upper,pow_slow (2*kap)]

theorem Licensed.band (h : Licensed Λ g) {i : Hy ℕ} (hi : Ev (i ≤ nk Λ)) :
    Band Λ (rung i) :=
  h.band_of_mem (hi.mono rung_mem)

namespace Band

variable (b : Band Λ k)
include b

theorem fast : 1 ≺[faint] k := by ugrow [b.low,NPos,N_fast]
theorem one : Ev (1 ≤ k) := by ugrow [b.low,N_one]
theorem pos : Ev (0 < k) := by ugrow [b.one]
theorem ne : Ev (k ≠ 0) := by ugrow [b.one]
theorem fourth : Ev (1 ≤ k^4) := by ugrow [b.one]
theorem nr_count : ↑(nr k) ≲[faint] 1 := count_double b.fourth (by ugrow [b.slow])

theorem width_last : Ev (width k (nr k) ≤ k ^ (-4 : ℝ)) := by
  have lo : Ev (k^4 ≤ two (nr k)) := b.fourth.mono fun h ↦ (two_doublings h).1
  unfold width
  ugrow [lo, b.one]

theorem width_pos (i : Hy ℕ) : Ev (0 < width k i) := by
  unfold width
  ugrow [b.pos, show Ev (1 ≤ two i) from .of_forall (one_two i)]

end Band

/-! ## The top cutoff -/

def Enough (j : ℕ) : Prop :=
  Ev (m ^ (-1000000 : ℝ) * (N ^ (-kap))^(2*j) ≤ tolerance)

theorem enough_exists : ∃ j : ℕ, 2 ≤ j ∧ Enough j := by
  have hp : 0 < alpha * kap := mul_pos alpha_pos kap_pos
  obtain ⟨j,h⟩ := exists_nat_gt
    (max 2 ((1000000 + 1000*alpha*kap)/(2*(alpha*kap))))
  have h₁ : 2 ≤ (j:ℝ) := (le_max_left ..).trans h.le
  have h₂ := (div_le_iff₀ (mul_pos (by norm_num) hp)).mp ((le_max_right ..).trans h.le)
  have exp : -alpha*(-1000*kap) ≤ -1000000 + (-alpha* -kap) * (↑(2*j) : ℝ) := by
    push_cast; linarith only [h₂]
  refine ⟨j, by exact_mod_cast h₁, Ev.of_forall ?_⟩
  intro u
  rw [tolerance,N, ← Real.rpow_mul m_pos.le, ← Real.rpow_mul_natCast m_pos.le,
    ← Real.rpow_add m_pos, ← Real.rpow_mul m_pos.le]
  have hm : m < 1 := m_lt_M.trans (M_lt_h.trans (h_lt_d.trans d_lt_one))
  exact Real.rpow_le_rpow_of_exponent_ge m_pos hm.le exp

theorem Licensed.cut_cost (h : Licensed Λ g) {j : ℕ} (hj : Enough j) :
    Ev ((highest Λ)⁻¹^(2*j) *
      (m ^ (-1000000 : ℝ) * (Λ * N ^ kap)^(2*j)) ≤ tolerance) := by
  have lo := h.high_range.left
  unfold high at lo
  have rel : Ev (0 ≤ (highest Λ)⁻¹ * (Λ * N ^ kap) ∧
      (highest Λ)⁻¹ * (Λ * N ^ kap) ≤ N ^ (-kap)) := by ugrow [lo, NPos, h.positive]
  unfold Enough at hj
  filter_upwards [hj,rel,mPos] with u hj rel mp
  rw [mul_left_comm, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rel.1 rel.2 _) (by positivity)).trans hj

theorem Licensed.geometry (h : Licensed Λ g) : Ev (Geometry g) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp regular
  have he : Ev (tolerance < r) := by ugrow [tol_fast, hr]
  filter_upwards [h.input, he] with u hc he
  exact ⟨hc.smooth, hc.symm, fun y hy ↦
    hb (by rw [Metric.mem_ball, dist_eq_norm]; exact (hc.small y hy).trans_lt he)⟩

def innerPlus := {y : E | ‖y‖ < 0.000011}

section
omit [Request] [Design] [Scene]

theorem innerPlus_open : IsOpen innerPlus := isOpen_lt continuous_norm continuous_const

theorem inner_sub : inner ⊆ innerPlus := by
  intro y hy
  exact (show ‖y‖ ≤ 0.00001 from hy).trans_lt (show _ < 0.000011 by norm_num)

def bank := {y : E | ‖y‖ < 0.000014}

private theorem dist_bound (z y : E) : ‖z‖ ≤ ‖y‖ + dist z y := by
  rw [add_comm]
  simpa using dist_triangle z y 0

theorem mid_mem {y z : E} (hy : y ∈ bank) (hz : dist z y ≤ 0.000002) : z ∈ mid :=
  (dist_bound z y).trans_lt (by
    exact (add_le_add (show ‖y‖ < 0.000014 from hy).le hz).trans_lt (by norm_num))

theorem bank_mem {y z : E} (hy : y ∈ innerPlus) (hz : dist z y ≤ 0.000002) : z ∈ bank :=
  (dist_bound z y).trans_lt (by
    exact (add_le_add (show ‖y‖ < 0.000011 from hy).le hz).trans_lt (by norm_num))

theorem plus_bank : innerPlus ⊆ bank := fun _ hy ↦ bank_mem hy (by simp; norm_num)
theorem plus_mid : innerPlus ⊆ mid :=
  fun _ hy ↦ mid_mem (plus_bank hy) (by simp; norm_num)

end

theorem Licensed.cutoff (h : Licensed Λ g) {j : ℕ} (hj : Enough j) (W : Wavelet j)
    {p : Hy Both} (hy : Ev (p.1 ∈ innerPlus)) (he : Ev (rad p.2 = 1)) (i : I4) :
    valAt p.1 (blur W (perturb g) p.2 i (highest Λ)⁻¹ -
      target (perturb g) p.2 i) ≲[faint] tolerance := by
  have top : Band Λ (highest Λ) := h.band (.of_forall le_rfl)
  have hr : Ev (0 < (highest Λ)⁻¹ ∧ (highest Λ)⁻¹ ≤ 0.000002) := by
    ugrow [top.one, top.fast]
  obtain ⟨c,hc⟩ := h.clipped
  refine Budget.Bound.trans
    (y := (cost W.k * (16*tolerance) + 16*tolerance) + (W.c*16)*tolerance)
    (.of_abs_le ?_) (by ugrow [])
  filter_upwards [h.geometry, hc.smooth, hc.close, hc.jet (2*j), hr, hy, he, h.cut_cost hj]
    with u hg hcs hn hj' hr hy he hs
  have hb : Metric.closedBall p.1 (highest Λ)⁻¹ ⊆ mid := fun _ hz ↦
    mid_mem (plus_bank hy) ((Metric.mem_closedBall.mp hz).trans hr.2)
  apply le_trans _ (le_abs_self _)
  refine (hg.blur_close W hcs hn hj' hr.1.le hb he i).trans (add_le_add le_rfl ?_)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hs
    (mul_nonneg W.c_nn (by norm_num)))

/-! ## Localization of the kernels -/

structure Zoom (Λ k r : Hy ℝ) : Prop extends Band Λ k where
  nonneg : Ev (0 ≤ r)
  small : Ev (r ≤ k ^ (-0.7 : ℝ))

theorem Band.iso (b : Band Λ k) : Zoom Λ k 0 where
  toBand := b
  nonneg := .of_forall le_rfl
  small := by ugrow [b.one]

theorem Band.cap (b : Band Λ k) (i : Hy ℕ) : Zoom Λ k (width k i) where
  toBand := b
  nonneg := by ugrow [b.width_pos i]
  small := by
    unfold width
    ugrow [b.one, show Ev (1 ≤ two i) from .of_forall (one_two i)]

section
omit [Request] [Design] [Scene]

theorem proj_size {e : Hy Sp} (he : Ev (‖e‖ ≤ 1)) : ‖proj e‖ ≲ 1 := by
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:Sp) 1).exists_bound_of_continuousOn
    proj_smooth.continuous.continuousOn
  have h : Ev (‖proj e‖ ≤ c) := he.mono fun he ↦ hc e (by simpa)
  ugrow [h]

theorem off_axis {X : ℝ → Sp} (hw : Walk X) (y z : E) :
    ‖space z - X (z 0)‖ ≤ ‖space y - X (y 0)‖ + 2*dist z y := by
  have he : space z - X (z 0) = sp (z-y) + (space y - X (y 0)) - (X (z 0)-X (y 0)) := by
    rw [space_sp, space_sp, sp_sub]
    abel
  rw [he, dist_eq_norm]
  have h : ‖X (z 0) - X (y 0)‖ ≤ ‖z-y‖ :=
    (norm_le_rad _).trans ((hw _ _).trans (norm_le_pi_norm (z-y) 0))
  exact (norm_sub_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add (norm_sp_le _) le_rfl)) h).trans (le_of_eq (by ring)))

def reach (k r : ℝ) (e : Sp) := k⁻¹ + r * (‖proj e‖ * 3)

theorem sample_reach {k r d : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hd : |d| ≤ 1)
    (p : Both) {z : E} (hz : z ∈ wide) {s : ℝ} (hs : s ∈ spanT) {x : Sp} (hx : x ∈ block) :
    dist (samples k r d p z s x) p.1 ≤ reach k r p.2 := by
  let u := tx s x
  have hu : ‖u‖ ≤ 1 := by simpa [cube] using (tx_cube s x).mpr ⟨hs,hx⟩
  have hv : ‖z + d • u‖ ≤ 3 := (norm_add_le ..).trans (by
    rw [norm_smul]
    exact (add_le_add (show ‖z‖ ≤ 2 by simpa [wide] using hz)
      ((mul_le_of_le_one_left (norm_nonneg _) hd).trans hu)).trans (by norm_num))
  unfold samples sample capMap isoMap reach
  rw [dist_comm, dist_eq_norm, sub_sub, sub_sub_cancel]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ k⁻¹)]
    exact mul_le_of_le_one_right (by positivity) hu
  · rw [smul_apply, norm_smul, Real.norm_of_nonneg hr]
    gcongr
    exact ((proj p.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
end

def focus [Moment] (X : ℝ → Sp) : Set E :=
  {y ∈ innerPlus | ‖space y - X (y 0)‖ ≤ N ^ (-0.02 : ℝ)}

namespace Zoom

variable {r : Hy ℝ} (b : Zoom Λ k r) {p : Hy Both}
include b

theorem close {e : Hy Sp} (he : Ev (‖e‖ ≤ 1)) :
    Ev (reach k r e ≤ 0.000002 ∧
      N ^ (-0.02 : ℝ) + 2 * reach k r e ≤ N ^ (-0.01 : ℝ)) := by
  unfold reach
  ugrow [proj_size he, b.low, b.nonneg, b.small, NPos, N_fast]

theorem sample_mid (he : Ev (‖p.2‖ ≤ 1)) (hy : Ev (p.1 ∈ bank)) {d : ℝ} (hd : |d| ≤ 1) :
    Ev (∀ z ∈ wide, ∀ s ∈ spanT, ∀ x ∈ block, samples k r d p z s x ∈ mid) := by
  filter_upwards [hy, b.pos, b.nonneg, b.close he] with u hy hk hr hc z hz s hs x hx
  exact mid_mem hy ((sample_reach hk hr hd p hz hs hx).trans hc.1)

theorem sample_tube {X : Hy (ℝ → Sp)} (hw : Ev (Walk X))
    (he : Ev (‖p.2‖ ≤ 1)) (hy : Ev (p.1 ∈ focus X)) {d : ℝ} (hd : |d| ≤ 1) :
    Ev (∀ z ∈ wide, ∀ s ∈ spanT, ∀ x ∈ block, samples k r d p z s x ∈ tube X) := by
  filter_upwards [hw, hy, b.pos, b.nonneg, b.close he] with u hw hy hk hr hc z hz s hs x hx
  have h := sample_reach hk hr hd p hz hs hx
  exact ⟨mid_sub (mid_mem (plus_bank hy.1) (h.trans hc.1)),
    (off_axis hw p.1 _).trans ((add_le_add hy.2 (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ 2))).trans hc.2)⟩

end Zoom

theorem focus_tube : Ev (∀ X, focus X ⊆ tube X) := by
  have h : Ev (N ^ (-0.02 : ℝ) ≤ N ^ (-0.01 : ℝ)) := by ugrow [N_one]
  exact h.mono fun h _ _ hy ↦ ⟨mid_sub (plus_mid hy.1), hy.2.trans h⟩

end

open RM Ultra Years Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Scene]

/-! ## Amplitude on the tube -/

def pool [Moment] (Λ : ℝ) (f : TimeFn) := spread (rungs Λ) f

structure Frame (Λ : Hy ℝ) (g : Hy SpaceTime) (X : Hy (ℝ → Sp)) (f : Hy TimeFn) :
    Prop extends Licensed Λ g where
  walk : Ev (Walk X)
  env : Ev (Envelope Λ g X (rungs Λ) f)

structure Spot (Λ : Hy ℝ) (g : Hy SpaceTime) (X : Hy (ℝ → Sp)) (f : Hy TimeFn)
    (y : Hy E) (A : Hy ℝ) : Prop extends Frame Λ g X f where
  focus : Ev (y ∈ focus X)
  scale : Ev (A = √(pool Λ f (y 0)))

structure Pose (Λ : Hy ℝ) (g : Hy SpaceTime) (X : Hy (ℝ → Sp)) (f : Hy TimeFn)
    (p : Hy Both) (A : Hy ℝ) : Prop extends Spot Λ g X f p.1 A where
  rad : Ev (rad p.2 = 1)

variable {Λ k r A : Hy ℝ} {g : Hy SpaceTime} {X : Hy (ℝ → Sp)} {f : Hy TimeFn}
  {y : Hy E} {p : Hy Both}

theorem Licensed.frame (h : Licensed Λ g) (hw : Ev (Walk X)) :
    ∃ f : Hy TimeFn, Frame Λ g X f := by
  have he : Ev (∃ f : TimeFn, Envelope Λ g X (rungs Λ) f) := by
    filter_upwards [h.input, hw, tolPos, lowPos, h.positive] with i hc hw ht hl hp
    exact (hc.tube _ hw).envelope ht hl hp _
  obtain ⟨f,hf⟩ := ev_exists.mp he
  exact ⟨f,h,hw,hf⟩

theorem Licensed.spot (h : Licensed Λ g) (hy : Ev (y ∈ innerPlus)) :
    ∃ (X : Hy (ℝ → Sp)) (f : Hy TimeFn) (A : Hy ℝ), Spot Λ g X f y A := by
  let X : Hy (ℝ → Sp) := fun _ ↦ space y
  have hw : Ev (Walk X) := .of_forall fun t s ↦ by simp [X]
  obtain ⟨f,hf⟩ := h.frame hw
  refine ⟨X, f, √(pool Λ f (y 0)), hf, ?_, Ev.of_forall rfl⟩
  filter_upwards [hy,NPos] with i hy hn
  exact ⟨hy,by simp only [X, sub_self, norm_zero]; positivity⟩

def volumeT := volume.real spanT

theorem Frame.acct (h : Frame Λ g X f) :
    Ev (Account (pool Λ f)
      ((1 + (rungs Λ).card * volumeT) * (volumeT + 1 + 1 + (rungs Λ).card))) :=
  h.env.mono fun e ↦ e.acct.spread _

theorem Frame.mass (h : Frame Λ g X f) : (∫ t, pool Λ f t) ≲[faint] 1 :=
  Budget.Bound.trans (.of_le (h.acct.mono fun a ↦ integral_nonneg a.nn)
    (h.acct.mono fun a ↦ a.mass)) (by ugrow [h.rungs_count])

theorem Frame.control (h : Frame Λ g X f) : Ev (TubeControl Λ g X) :=
  (h.input.and h.walk).mono fun a ↦ a.1.tube _ a.2

namespace Spot
variable (h : Spot Λ g X f y A)
include h

theorem plus_mem : Ev (y ∈ innerPlus) := h.focus.mono fun a ↦ a.1
theorem mid_mem : Ev (y ∈ mid) := h.plus_mem.mono fun a ↦ plus_mid a
theorem box_mem : Ev (y ∈ box) := h.mid_mem.mono fun a ↦ mid_sub a
theorem tube_mem : Ev (y ∈ tube X) := (focus_tube.and h.focus).mono fun a ↦ a.1 _ a.2

theorem sq_eq : Ev (A^2 = pool Λ f (y 0)) :=
  (h.scale.and h.acct).mono fun a ↦ by rw [a.1, Real.sq_sqrt (a.2.nn _)]

theorem floor_le : Ev (1 ≤ f (y 0) ∧ √(f (y 0)) ≤ A) := by
  filter_upwards [h.env, h.box_mem, h.scale] with i e hy ha
  constructor
  · have hn : |y 0| ≤ 1 := (norm_le_pi_norm y 0).trans
      ((show ‖y‖ ≤ 0.00002 from hy).trans (by norm_num))
    exact e.one _ (by simpa [spanT, ← abs_le] using hn)
  · rw [ha]
    exact Real.sqrt_le_sqrt (le_spread _ e.acct.nn _)

theorem one_le : Ev (1 ≤ A) := by ugrow [h.floor_le]

theorem val : ‖g y - ESU.eta‖ ≲[faint] (tolerance / √Λ) * A := by
  have b : Ev (‖g y - ESU.eta‖ ≤ (tolerance / √Λ) * √(f (y 0))) :=
    (h.env.and h.tube_mem).mono fun a ↦ a.1.val _ a.2
  ugrow [b, h.floor_le]

theorem tiny : ‖g y - ESU.eta‖ ≲[faint] tolerance :=
  .of_le (Ev.of_forall (norm_nonneg _))
    ((h.input.and h.box_mem).mono fun a ↦ a.1.small _ a.2)

theorem first : ‖grad g y‖ ≲[faint] tolerance * √Λ * A := by
  have b : Ev (‖grad g y‖ ≤ (tolerance * √Λ) * √(f (y 0))) :=
    (h.env.and h.tube_mem).mono fun a ↦ a.1.first _ a.2
  ugrow [b, h.floor_le]

theorem cheapWeight (b : Band Λ k) : Ev (CheapWeight (premium f k (y 0) (A^2))) := by
  have pos : Ev (0 < A^2) := by ugrow [h.one_le]
  filter_upwards [h.env,pos,h.sq_eq,b.ne,b.mem] with i e hp he hk hm
  exact premium_ok e.acct.int e.acct.nn hk hm _ hp he.symm.le

theorem premiumPays (k s : Hy ℝ) :
    Ev (1 ≤ premium f k (y 0) (A^2) s ∧ 0 ≤ f (y 0 - k⁻¹*s) ∧
      f (y 0 - k⁻¹*s) ≤
        A^2 * premium f k (y 0) (A^2) s) := by
  filter_upwards [h.env,h.one_le] with i e ha
  have hp : 0 < A^2 := by positivity
  unfold premium
  exact ⟨le_add_of_nonneg_right (div_nonneg (e.acct.nn _) hp.le), e.acct.nn _,
    (div_le_iff₀' hp).mp (le_add_of_nonneg_left zero_le_one)⟩

end Spot

theorem Pose.norm (h : Pose Λ g X f p A) : Ev (‖p.2‖ ≤ 1) :=
  h.rad.mono fun he ↦ (norm_le_rad _).trans he.le

omit [Request] [Design] [Scene] in
theorem unitWeight : CheapWeight (fun _ ↦ 1) :=
  ⟨fun _ ↦ zero_le_one, integrableOn_const span_compact.measure_lt_top.ne, by simp⟩

/-! ## Estimates of kernel terms -/

variable {T : Hy (Sp → Op)}

theorem Licensed.cook_sup (h : Licensed Λ g) (b : Zoom Λ k r)
    (he : Ev (‖p.2‖ ≤ 1)) (hy : Ev (p.1 ∈ bank)) (ht : Cook k r T) (i j : I4) :
    readOp T (perturb g i j) p ≲[faint] tolerance := by
  refine ht.estimate_plain he (Ev.of_forall unitWeight) fun z hz s hs x hx ↦ ?_
  refine Budget.Bound.of_abs_le ?_
  filter_upwards [h.input, h.geometry, b.sample_mid he hy (show |(0:ℝ)| ≤ 1 by norm_num),
    hz, hs, hx] with n hg geo hm hz hs hx
  change |valAt (samples k r 0 p z s x) (perturb g i j)| ≤ |tolerance * 1|
  have hs' := hm z hz s hs x hx
  rw [geo.val_perturb hs', mul_one]
  exact ((entry _ _ _).trans (hg.small _ (mid_sub hs'))).trans (le_abs_self _)

namespace Pose

variable (h : Pose Λ g X f p A) (b : Zoom Λ k r)
include h

theorem bank_mem : Ev (p.1 ∈ bank) := h.plus_mem.mono fun a ↦ plus_bank a

include b

theorem samples_ok {d : ℝ} (hd : |d| ≤ 1)
    {z : Hy E} (hz : Ev (z ∈ wide)) {s : Hy ℝ} (hs : Ev (s ∈ spanT)) :
    Ev ((∀ x ∈ block, samples k r d p z s x ∈ mid) ∧
      (∀ x ∈ block, samples k r d p z s x ∈ tube X)) := by
  filter_upwards [b.sample_mid h.norm h.bank_mem hd, b.sample_tube h.walk h.norm h.focus hd,
    hz, hs] with i hm ht hz hs
  exact ⟨hm z hz s hs, ht z hz s hs⟩

theorem plain (ht : Cook k r T) {F : Hy Fn} {M : Hy ℝ}
    (bound : ∀ (y : Hy E) (w : Hy ℝ), Ev (y ∈ mid) → Ev (1 ≤ w) →
      (‖g y - ESU.eta‖ ≲[faint] (tolerance / √Λ) * (A * √w)) →
      (‖grad g y‖ ≲[faint] (tolerance * √Λ) * (A * √w)) →
      (valAt y F ≲[faint] M * w)) :
    readOp T F p ≲[faint] M := by
  refine ht.estimate_plain h.norm (h.cheapWeight b.toBand) fun z hz s hs x hx ↦ ?_
  have ok := h.samples_ok b (by norm_num : |(0:ℝ)| ≤ 1) hz hs
  let y : Hy E := samples k r 0 p z s x
  have both : Ev (y ∈ mid ∧
      ‖g y - ESU.eta‖ ≤ tolerance / √Λ * √(f (p.1 0 - k⁻¹*s)) ∧
      ‖grad g y‖ ≤ tolerance * √Λ * √(f (p.1 0 - k⁻¹*s))) := by
    filter_upwards [ok,hx,h.env] with i ok hx e
    have eq : y 0 = p.1 0 - k⁻¹*s := samples_time
    rw [← eq]
    exact ⟨ok.1 x hx, e.val y (ok.2 x hx), e.first y (ok.2 x hx)⟩
  have hp := h.premiumPays k s
  exact bound y _ both.left hp.left (by ugrow [hp, both.right.left]) (by ugrow [hp, both.right.right])

theorem cooked_h (ht : Cook k r T) (i j : I4) :
    readOp T (perturb g i j) p ≲[faint] tolerance / √Λ * A := by
  refine h.plain b ht fun y w hy hw hv _ ↦ ?_
  have le : Ev (|valAt y (perturb g i j)| ≤ ‖g y - ESU.eta‖) :=
    (h.geometry.and hy).mono fun a ↦ by rw [a.1.val_perturb a.2]; exact entry ..
  ugrow [hw,hv,le]

theorem cooked_grad (ht : Cook k r T) (a i j : I4) :
    readOp T (P a • perturb g i j) p ≲[faint] tolerance * √Λ * A := by
  refine h.plain b ht fun y w hy hw _ hv ↦ ?_
  have le : Ev (|valAt y (P a • perturb g i j)| ≤ ‖grad g y‖) :=
    (h.geometry.and hy).mono fun b ↦ by rw [b.1.pd_perturb b.2]; exact grad_entry ..
  ugrow [hw,hv,le]

theorem cooked_error (ht : Cook k r T) (a i j : I4) :
    readOp T (errorChrist g a i j) p ≲[faint] tolerance * A^2 := by
  refine h.plain b ht fun y w hy hw hv hd ↦ ?_
  have le : Ev (|valAt y (errorChrist g a i j)| ≤ 96 * ‖g y - ESU.eta‖ * ‖grad g y‖) :=
    (h.geometry.and hy).mono fun h ↦ h.1.error_bound h.2 a i j
  ugrow [hw,hv,hd,le,tol_fast]

theorem cooked_main (ht : Cook k r T) (i j : I4) :
    readOp T (mainRic g i j) p ≲[faint] k * tolerance * A^2 := by
  have dh : |(0:ℝ)| ≤ 1 := by norm_num
  refine ht.estimate h.norm dh (h.cheapWeight b.toBand) fun z hz s hs ↦ ?_
  have ok := h.samples_ok b dh hz hs
  have bound : Ev (|billSlice (mainRic g i j) k r 0 p z s| ≤
      9216 * ((tolerance * √k * √(f (p.1 0 - k⁻¹*s)))^2 * (1 + volume.real block)) +
      volume.real block * (2*tolerance)) := by
    filter_upwards [h.input,h.geometry,h.rad,h.env,b.pos,b.nonneg,ok,tolPos,b.mem,b.low]
      with n hg geo he e hk hr ok hp hm hl
    exact (geo.bill_main hg ok.1 i j).trans (add_le_add
      (mul_le_mul_of_nonneg_left (geo.energy_local hk hr he ok.2 e hp hm hl) (by norm_num))
      le_rfl)
  ugrow [bound,h.premiumPays k s,tol_fast,b.one,h.one_le]

/-- Using a shear in the kernel variables. The gain in the Jacobian
offsets the angular derivative cost. -/
theorem cooked_sharp (ht : Cook k r T) (a i j : I4) :
    readOp T (P a • perturb g i j) p ≲[faint]
      tolerance * N ^ kap * k / (1 + k*r) := by
  have dh : |(1:ℝ)| ≤ 1 := by norm_num
  refine ht.estimate h.norm dh (Ev.of_forall unitWeight) fun z hz s hs ↦ ?_
  simp only [mul_one]
  let F : Hy (Sp → ℝ) :=
    fun x ↦ valAt (samples k r 1 p z s x) (P a • perturb g i j)
  have hc : Ev (Continuous F) :=
    Ev.of_forall ((smooth' _).continuous.comp samples_cont)
  have hp : Ev (0 < tolerance * N ^ kap * k / (1 + k*r)) := by
    ugrow [tolPos, NPos, b.pos, b.nonneg]
  refine block_sq hp hc ?_
  have ok := h.samples_ok b dh hz hs
  have hb : Ev (0 ≤ ∫ x in block, F x ^ 2) :=
    .of_forall (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb' : Ev ((∫ x in block, F x ^ 2) ≤
      k^3 / (1 + k*r)^2 * (tolerance / √Λ)^2) := by
    filter_upwards [h.geometry,b.pos,b.nonneg,h.rad,h.control,ok] with n geo hk hr he hc ok
    exact (geo.grad_sample ok.1 a i j).trans (geo.energy_shear hk hr he hc ok.2)
  refine Budget.Bound.trans (Budget.Bound.of_le hb hb') ?_
  ugrow [b.high,b.pos,NPos,h.positive]

end Pose

def viaX (k : ℝ) (i : I4) (T : Sp → Op) (e : Sp) := (Sym.mk k e).X i * T e

omit [Request] [Design] [Scene] in
theorem viaX_act (k : ℝ) (i : I4) (T : Sp → Op) (e) (f : Fn) :
    viaX k i T e • f = k⁻¹ • (T e • P i • f) := by
  rw [viaX, mul_comm, mul_smul, Sym.X, Pi.smul_apply, smul_assoc, smul_comm (T e)]

omit [Request] [Design] [Scene] in
theorem viaX_read (k : ℝ) (i : I4) (T : Sp → Op) (f : Fn) (p : Both) :
    readOp (viaX k i T) f p = k⁻¹ * readOp T (P i • f) p := by
  simp only [readOp, readFn, viaX_act, map_smul, smul_eq_mul]

omit [Request] [Design] [Scene] in
theorem Cook.via (ht : Cook k r T) (i) : Cook k r (viaX k i T) := mult_X i ht

omit [Request] [Design] [Scene] in
theorem bound_fin {ι : Type*} {f : Hy (ι → ℝ)} {b : Budget} {x : Hy ℝ}
    (h : ∀ i : ι, f i ≲[b] x) (s : Finset ι) : (∑ i ∈ s, f i) ≲[b] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; ugrow [h i,ih]

namespace Pose
variable (h : Pose Λ g X f p A) (b : Zoom Λ k r)
include h b

theorem cooked_derror (ht : Cook k r T) (a t i j : I4) :
    readOp T (P a • errorChrist g t i j) p ≲[faint] k * tolerance * A^2 := by
  have eq : Ev (readOp (viaX k a T) (errorChrist g t i j) p =
      k⁻¹ * readOp T (P a • errorChrist g t i j) p) :=
    .of_forall (viaX_read ..)
  ugrow [eq,h.cooked_error b (ht.via a) t i j,b.ne]

theorem cooked_ric (ht : Cook k r T) (i j : I4) :
    readOp T (ric P (perturb g) i j) p ≲[faint] k * tolerance * A^2 := by
  simp only [ric_decomp, readOp, readFn, smul_add, Finset.smul_sum, smul_sub,
    map_add, map_sum, map_sub]
  refine Budget.Bound.add (h.cooked_main b ht i j) (bound_fin (fun a ↦ ?_) _)
  exact (h.cooked_derror b ht _ _ _ _).sub (h.cooked_derror b ht _ _ _ _)

theorem bill {S : Hy (Sp → Form Op)} (hs : Recipe k r S) (i : I4) :
    valAt p.1 ((Sym.mk k p.2).bill (perturb g) i (S p.2)) ≲[faint] tolerance * A^2 := by
  have bound :
      valAt p.1 ((Sym.mk k p.2).X i • pair (ric P (perturb g)) (S p.2)) ≲[faint]
        k * tolerance * A^2 := by
    simp only [pair_def, Finset.smul_sum, map_sum, ← mul_smul]
    exact bound_fin (fun a ↦ bound_fin (fun c ↦ h.cooked_ric b ((hs a c).via i) a c) _) _
  simp only [Sym.bill, map_smul, smul_eq_mul]
  ugrow [bound]

theorem cooked_angle (ht : Cook k r T) (a i j : I4) (d : Fin 3) :
    fderiv ℝ (readOp (viaX k a T) (perturb g i j)) p (baseE d) ≲[faint]
      tolerance * N ^ kap := by
  obtain ⟨U,V,hu,hv,ha⟩ := ht.angular b.ne d
  have eq : Ev (fderiv ℝ (readOp (viaX k a T) (perturb g i j)) p (baseE d) =
      k⁻¹ * (readOp U (P a • perturb g i j) p +
        (k*r) * readOp V (P a • perturb g i j) p)) := by
    filter_upwards [ht.ready,ha] with n hc ha
    have hd := (hc (P a • perturb g i j)).differentiable (by simp)
    rw [show readOp (viaX k a T) (perturb g i j) =
      fun x => k⁻¹ * readOp T (P a • perturb g i j) x from funext (viaX_read _ _ _ _),
      fderiv_const_mul (hd p), smul_apply, ha.read _ hd, smul_eq_mul]
  ugrow [eq,h.cooked_sharp b hu a i j,h.cooked_sharp b hv a i j,b.pos,b.nonneg]

end Pose

/-! ## Sums and transport repairs -/

abbrev Raw := Sp → Fn

structure Healthy (Λ A : Hy ℝ) (p : Hy Both) (u : Hy Raw) : Prop where
  smooth : Ev (ContDiff ℝ ∞ (readFn u))
  jets : AllJetAt coarse 1 (readFn u) p
  small : readFn u p ≲[faint] tolerance
  value : readFn u p ≲[faint] tolerance / √Λ * A
  grad (i : I4) : valAt p.1 (P i • u p.2) ≲[faint] tolerance * √Λ * A
  angle (i : Fin 3) : fderiv ℝ (readFn u) p (baseE i) ≲[faint] tolerance * N ^ kap

structure Fixes (Λ A : Hy ℝ) (p : Hy Both) (u : Hy Raw) (t : Hy Fn) : Prop
    extends Healthy Λ A p u where
  fee : valAt p.1 (t - DP (plus p.2) • u p.2) ≲[faint] tolerance * A^2

variable {u v : Hy Raw} {t w : Hy Fn} {ι : Type*}

section
omit [Request] [Design] [Scene]

theorem bound_sum {b : Budget} {S : Hy (Finset ι)} {f : Hy (ι → ℝ)} {a : Hy ℝ}
    (hs : ↑S.card ≲[b] 1) (h : ∀ i : Hy ι, Ev (i ∈ S) → f i ≲[b] a) :
    (∑ i ∈ S, f i) ≲[b] a := by
  have hb : ‖∑ i ∈ S, f i‖ ≲[b] a :=
    Budget.Bound.norm_sum_of_card hs fun i hi ↦ by simp only [Real.norm_eq_abs]; ugrow [h i hi]
  simp only [Real.norm_eq_abs] at hb
  ugrow [hb]

theorem read_zero : readFn 0 = fun _ ↦ 0 := by ext; simp [readFn]

theorem read_add (u v : Raw) : readFn (u+v) = readFn u + readFn v := by
  ext p; simp [readFn]

theorem read_sum (S : Finset ι) (u : ι → Raw) :
    readFn (∑ i ∈ S, u i) = ∑ i ∈ S, readFn (u i) := by
  ext p; simp [readFn, Finset.sum_apply]

end

theorem Healthy.zero : Healthy Λ A p 0 := by
  constructor
  · simp only [read_zero]
    exact Ev.of_forall contDiff_const
  · simp only [read_zero]; exact AllJetAt.zero
  · simp [readFn]; ugrow []
  · simp [readFn]; ugrow []
  · intro; simp; ugrow []
  · intro; simp [read_zero]; ugrow []

theorem Healthy.add (hu : Healthy Λ A p u) (hv : Healthy Λ A p v) :
    Healthy Λ A p (u + v) := by
  constructor <;> simp only [read_add, Pi.add_apply, smul_add, map_add]
  · exact (hu.smooth.and hv.smooth).mono fun a ↦ a.1.add a.2
  · exact hu.jets.add hv.jets
  · exact hu.small.add hv.small
  · exact hu.value.add hv.value
  · exact fun i ↦ (hu.grad i).add (hv.grad i)
  · intro i
    refine Budget.Bound.trans (.of_abs_le ?_) ((hu.angle i).add (hv.angle i))
    filter_upwards [hu.smooth,hv.smooth] with n cu cv
    rw [fderiv_add (cu.differentiable (by simp) p) (cv.differentiable (by simp) p)]
    exact le_rfl

theorem Healthy.fin {u : Hy (ι → Raw)} (hu : ∀ i : ι, Healthy Λ A p (u i))
    (S : Finset ι) : Healthy Λ A p (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Healthy.zero
  | @insert i S hi ih => simp only [Finset.sum_insert hi]; exact (hu i).add ih

theorem Healthy.sum {S : Hy (Finset ι)} {u : Hy (ι → Raw)}
    (hs : ↑S.card ≲[faint] 1)
    (hu : ∀ i : Hy ι, Ev (i ∈ S) → Healthy Λ A p (u i)) :
    Healthy Λ A p (∑ i ∈ S, u i) := by
  have hc : Ev (∀ i ∈ S, ContDiff ℝ ∞ (readFn (u i))) :=
    ev_forall.mpr fun i ↦ ev_imp.mpr fun hi ↦ (hu i hi).smooth
  have hsum : Ev (ContDiff ℝ ∞ (∑ i ∈ S, readFn (u i))) := hc.mono fun hc ↦ by
    simpa only [← Finset.sum_apply] using ContDiff.sum hc
  constructor <;> simp only [read_sum, Finset.sum_apply, Finset.smul_sum, map_sum]
  · exact hsum
  · intro j
    have le : (j:ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top
    refine ⟨hsum.mono fun h ↦ (h.of_le le).contDiffAt, Budget.Bound.trans
      (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (bound_sum
        (f := fun i ↦ jnorm j (readFn (u i)) p)
        (show ↑S.card ≲[coarse] 1 by ugrow [faint_coarse,hs]) (fun i hi ↦ ((hu i hi).jets j).2))⟩
    exact hc.mono fun h ↦ jnorm_sum (fun i hi ↦ ((h i hi).of_le le).contDiffAt)
  · exact bound_sum hs fun i hi ↦ (hu i hi).small
  · exact bound_sum hs fun i hi ↦ (hu i hi).value
  · exact fun d ↦ bound_sum hs fun i hi ↦ (hu i hi).grad d
  · intro d
    refine Budget.Bound.trans (.of_abs_le ?_) (bound_sum
      (f := fun i ↦ fderiv ℝ (readFn (u i)) p (baseE d)) hs fun i hi ↦ (hu i hi).angle d)
    exact hc.mono fun h ↦ by
      rw [fderiv_sum (fun i hi ↦ (h i hi).differentiable (by simp) p),
        sum_apply]

theorem Fixes.adjust (hu : Fixes Λ A p u t)
    (he : valAt p.1 (w - t) ≲[faint] tolerance * A^2) : Fixes Λ A p u w := by
  refine ⟨hu.toHealthy, Budget.Bound.trans (.of_abs_le ?_) (he.add hu.fee)⟩
  exact .of_forall (by intro; rw [← map_add, sub_add_sub_cancel])

theorem Fixes.congr (hu : Fixes Λ A p u t) (he : Ev (t = w)) : Fixes Λ A p u w := by
  refine hu.adjust ?_
  refine Budget.Bound.trans (y := 0) (.of_abs_le (he.mono fun e ↦ by rw [e]; simp)) ?_
  ugrow []

theorem Fixes.add (hu : Fixes Λ A p u t) (hv : Fixes Λ A p v w) :
    Fixes Λ A p (u + v) (t + w) := by
  refine ⟨hu.toHealthy.add hv.toHealthy,
    Budget.Bound.trans (.of_abs_le ?_) (hu.fee.add hv.fee)⟩
  exact .of_forall (by intro; rw [← map_add, Pi.add_apply, smul_add, add_sub_add_comm])

theorem Fixes.sum {S : Hy (Finset ι)} {u : Hy (ι → Raw)} {t : Hy (ι → Fn)}
    (hs : ↑S.card ≲[faint] 1)
    (hu : ∀ i : Hy ι, Ev (i ∈ S) → Fixes Λ A p (u i) (t i)) :
    Fixes Λ A p (∑ i ∈ S, u i) (∑ i ∈ S, t i) := by
  refine ⟨Healthy.sum hs (fun i hi ↦ (hu i hi).toHealthy), ?_⟩
  simp only [Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib, map_sum]
  exact bound_sum hs fun i hi ↦ (hu i hi).fee

theorem Fixes.steps (n : Hy ℕ) (hn : ↑n ≲[faint] 1)
    (z : Hy (ℕ → Fn)) {u : Hy (ℕ → Raw)}
    (step : ∀ i : Hy ℕ, Ev (i < n) → Fixes Λ A p (u i) (z (i+1) - z i)) :
    Fixes Λ A p (∑ i ∈ Finset.range n, u i) (z n - z 0) := by
  refine Fixes.congr (t := ∑ i ∈ Finset.range n, (z (i+1) - z i)) ?_
    (Ev.of_forall (Finset.sum_range_sub ..))
  exact Fixes.sum (by simpa using hn) fun i hi ↦ step i (hi.mono Finset.mem_range.mp)

abbrev Weights := Sp → Form Op

def filling (g : SpaceTime) (i : I4) (k : ℝ) (U : Weights) : Raw :=
  fun e ↦ (Sym.mk k e).fill (perturb g) i (U e)

omit [Request] [Design] [Scene] in
theorem filling_formula (g i k U) :
    filling g i k U =
      ∑ a, ∑ c, fun e ↦ viaX k i (fun e ↦ U e a c) e • perturb g a c := by
  funext e
  simp only [filling, Sym.fill, pair_def, Finset.smul_sum, ← mul_smul,
    viaX, Finset.sum_apply]

namespace Pose

variable (h : Pose Λ g X f p A) (b : Zoom Λ k r)
include h b

theorem jets (ht : Cook k r T) (i j : I4) :
    AllJetAt coarse 1 (readOp T (perturb g i j)) p := by
  refine Cook.jets b.ne b.slow.1 ?_ (fun U hu ↦ ?_) ht
  · ugrow [b.nonneg,b.small,b.one]
  · simp only [Real.norm_eq_abs]
    ugrow [h.toLicensed.cook_sup b h.norm h.bank_mem hu i j,tol_fast,faint_coarse]

theorem healthy_term (ht : Cook k r T) (a i j : I4) :
    Healthy Λ A p (fun e ↦ viaX k a T e • perturb g i j) where
  smooth := (ht.via a).ready.mono fun hc ↦ hc _
  jets := h.jets b (ht.via a) i j
  small := h.toLicensed.cook_sup b h.norm h.bank_mem (ht.via a) i j
  value := h.cooked_h b (ht.via a) i j
  grad d := by
    simp_rw [smul_comm (P d)]
    exact h.cooked_grad b (ht.via a) d i j
  angle d := h.cooked_angle b ht a i j d

theorem healthy_fill {U : Hy Weights} (hu : Recipe k r U) (i : I4) :
    Healthy Λ A p (filling g i k U) := by
  simp only [filling_formula]
  exact Healthy.fin (fun a ↦ Healthy.fin (fun c ↦ h.healthy_term b (hu a c) i a c) _) _

theorem fix_of_bill {U S : Hy Weights} (hu : Recipe k r U) (hs : Recipe k r S)
    (i : I4)
    (eq : Ev (t = (Sym.mk k p.2).bill (perturb g) i (S p.2) +
      DP (plus p.2) • filling g i k U p.2)) :
    Fixes Λ A p (filling g i k U) t := by
  refine ⟨h.healthy_fill b hu i, Budget.Bound.trans (.of_abs_le ?_) (h.bill b hs i)⟩
  exact eq.mono fun eq ↦ by rw [eq, add_sub_cancel_right]

end Pose

theorem Licensed.cook_PD (h : Licensed Λ g) (b : Zoom Λ k r)
    (he : Ev (‖p.2‖ ≤ 1)) (hy : Ev (p.1 ∈ bank))
    (ht : Cook k r T) (d i j : I4) :
    valAt p.1 (P d • T p.2 • perturb g i j) ≲[faint] k * tolerance := by
  have eq : Ev (readOp (viaX k d T) (perturb g i j) p =
      k⁻¹ * valAt p.1 (P d • T p.2 • perturb g i j)) := Ev.of_forall (by
    intro; simp [readOp, readFn, viaX, Sym.X, smul_assoc, mul_smul])
  ugrow [eq,h.cook_sup b he hy (ht.via d) i j,b.ne]

theorem Licensed.filling_PD (h : Licensed Λ g) (b : Zoom Λ k r)
    (he : Ev (‖p.2‖ ≤ 1)) (hy : Ev (p.1 ∈ bank))
    {U : Hy Weights} (hu : Recipe k r U) (d i : I4) :
    valAt p.1 (P d • filling g i k U p.2) ≲[faint] k * tolerance := by
  simp only [filling_formula, Finset.sum_apply, Finset.smul_sum, map_sum]
  exact bound_fin (fun a ↦ bound_fin
    (fun c ↦ h.cook_PD b he hy ((hu a c).via i) d a c) _) _

/-! ## Tiny smoothing error -/

section
omit [Request] [Design] [Scene]

theorem value_shift (f : Fn) (y v : E) :
    ∃ z, dist z y ≤ ‖v‖ ∧ valAt (y+v) f - valAt y f = valAt z (DP v • f) := by
  let F (s : ℝ) := f.val (y+s • v)
  have hd s : HasDerivAt F (valAt (y+s • v) (DP v • f)) s := by
    rw [DP_apply]
    apply (diff f _).hasFDerivAt.comp_hasDerivAt s
    simpa using ((hasDerivAt_id' s).smul_const v).const_add y
  have c : Differentiable ℝ F := fun s ↦ (hd s).differentiableAt
  obtain ⟨s,⟨hs,h⟩,e⟩ := exists_deriv_eq_slope F zero_lt_one
    c.continuous.continuousOn c.differentiableOn
  refine ⟨y+s • v, ?_, ?_⟩
  · simpa [norm_smul, abs_of_pos hs] using mul_le_of_le_one_left (norm_nonneg v) h.le
  · rw [← (hd s).deriv, e]
    simp [F]; rfl

theorem smear_integral {J : Ker} (hJ : C 0 J = 1) (A : Map4) (f : Fn) (y) :
    valAt y (C A J • f - f) =
      ∫ u in cube, J.val u * (valAt (y + -(A u)) f - valAt y f) := by
  conv_lhs => rw [map_sub, show valAt y f = valAt y (C 0 J • f) by rw [hJ, one_smul]]
  rw [C_apply,C_apply, ← integral_sub]
  · simp [mul_add, sub_eq_add_neg]
  · exact cv_int ..
  · exact cv_int ..

theorem tiny_error {b : Budget} {M : Hy ℝ} {J : Ker} (hJ : C 0 J = 1)
    {A : Hy Map4} (ha : Ev (‖A‖ ≤ 0.000002)) {F : Hy Fn}
    (h : ∀ z : Hy E, Ev (z ∈ bank) → ∀ i : I4, valAt z (P i • F) ≲[b] M)
    (hy : Ev (y ∈ innerPlus)) :
    valAt y (C A J • F - F) ≲[b] ‖A‖ * M := by
  simp only [smear_integral hJ]
  suffices ‖∫ u in cube, J.val u * (valAt (y + -(A u)) F - valAt y F)‖ ≲[b] ‖A‖ * M by
    simp only [Real.norm_eq_abs] at this
    ugrow [this]
  refine Budget.Bound.norm_setIntegral (.of_forall cube_compact.measure_lt_top) fun u hu ↦ ?_
  have cj : J.val u ≲[b] 1 := by
    obtain ⟨c,hc⟩ := cube_compact.exists_bound_of_continuousOn
      (ksmooth J).continuous.continuousOn
    have hj : Ev (|J.val u| ≤ c) := hu.mono fun hu ↦ hc _ hu
    ugrow [hj]
  let v : Hy E := -(A u)
  have hv : Ev (‖v‖ ≤ ‖A‖) := hu.mono fun hu ↦ by
    rw [show ‖v‖ = ‖A u‖ from norm_neg _]
    exact (A.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa [cube] using hu))
  obtain ⟨z,hz⟩ := ev_exists.mp (Ev.of_forall (value_shift F y v))
  have zm : Ev (z ∈ bank) := by
    filter_upwards [hy,ha,hv,hz.left] with n hy ha hv hd
    exact bank_mem hy (hd.trans (hv.trans ha))
  have eq : valAt z (DP v • F) ≲[b] ‖A‖ * M := by
    simp only [DP_eq, Finset.sum_smul, smul_assoc, map_sum, map_smul, smul_eq_mul]
    refine bound_fin (fun i ↦ ?_) _
    have hi : Ev (|v i| ≤ ‖A‖) := hv.mono fun ha ↦ (norm_le_pi_norm v i).trans ha
    ugrow [hi,h z zm i]
  change volume.real cube * |J.val u * (valAt (y+v) F - valAt y F)| ≲[b] ‖A‖ * M
  ugrow [eq, hz.right, cj]

end

/-! ## The dyadic solution -/

section

variable {n : ℕ}

section
variable (W : Wavelet n)

def isoFix (g : SpaceTime) (i : I4) (k : ℝ) : Raw :=
  filling g i k (fun e ↦ (Sym.mk k e).isoU W)

def capFix (g : SpaceTime) (i : I4) (k r : ℝ) : Raw :=
  filling g i k (fun e ↦ (Sym.mk k e).capU W r)

def capsFix (g : SpaceTime) (i : I4) (k : ℝ) : Raw :=
  ∑ j ∈ Finset.range (nr k), capFix W g i k (width k (j+1))

def bandFix (g : SpaceTime) (i : I4) (k : ℝ) : Raw :=
  isoFix W g i k + capsFix W g i k

/-- The correction formula; all scales use the same kernels. -/
def solve [Moment] (Λ : ℝ) (g : SpaceTime) (i : I4) : Raw :=
  ∑ j ∈ Finset.range (nk Λ), bandFix W g i (rung (j+1))

def atBase (g : SpaceTime) (i : I4) (k : ℝ) (p : Both) : Fn :=
  (Sym.mk k p.2).base W (perturb g) i

def atCap (g : SpaceTime) (i : I4) (k : ℝ) (p : Both) (r : ℝ) : Fn :=
  (Sym.mk k p.2).smear W (perturb g) i r

def atBlur (g : SpaceTime) (i : I4) (p : Both) (r : ℝ) : Fn :=
  blur W (perturb g) p.2 i r

def blurWeights (k : ℝ) : Weights :=
  fun e ↦ C (isoMap k) W.k • nnForm e

omit [Request] [Design] [Scene]

theorem blur_recipe : Recipe k 0 (blurWeights W k) :=
  fun i j ↦ (cook_iso W.k).mul ((mult_n i).mul (mult_n j))

theorem blur_fill (g : SpaceTime) (i : I4) (p : Both) {k : ℝ} (hk : k ≠ 0) :
    atBlur W g i p k⁻¹ = k • filling g i k (blurWeights W k) p.2 := by
  unfold atBlur blur target filling blurWeights
  have := (Sym.mk k p.2).k_fill (perturb g) i hk
  dsimp at this
  rw [this, map_smul, smul_comm]
  rfl

end

namespace Pose

variable (h : Pose Λ g X f p A) (W : Wavelet n) (i : I4)
include h

theorem iso (b : Band Λ k) :
    Fixes Λ A p (isoFix W g i k)
      (atBlur W g i p k⁻¹ - atBlur W g i p (2*k⁻¹) - atBase W g i k p) :=
  h.fix_of_bill b.iso (iso_recipe W).1 (iso_recipe W).2 i
    (Ev.of_forall ((Sym.mk k p.2).isotropic_step W (perturb g) i))

theorem cap (b : Zoom Λ k r) :
    Fixes Λ A p (capFix W g i k r)
      (atCap W g i k p r - atCap W g i k p (2*r)) := by
  refine h.fix_of_bill b (transverse_recipe W b.ne).1 (transverse_recipe W b.ne).2 i ?_
  filter_upwards [b.ne,h.rad] with m hk he
  have dot : p.2 ⬝ᵥ p.2 = 1 := by rw [← rad_sq, he, one_pow]
  exact (Sym.mk k p.2).transverse_step W (perturb g) i hk dot r

theorem cheap_fill (b : Zoom Λ k r) {U : Hy Weights} (hu : Recipe k r U)
    {c : Hy ℝ} (hc : c ≲[faint] √Λ)
    (he : Ev (t = c • filling g i k U p.2)) :
    valAt p.1 t ≲[faint] tolerance * A^2 := by
  have eq : Ev (valAt p.1 t = c * readFn (filling g i k U) p) :=
    he.mono fun he ↦ by rw [he,map_smul]; rfl
  ugrow [eq,(h.healthy_fill b hu i).value,hc,h.one_le]

theorem cheap_low : valAt p.1 (atBlur W g i p low⁻¹) ≲[faint] tolerance * A^2 := by
  have lo : Band Λ low := by
    simpa only [rung_zero] using h.band (i := 0) (.of_forall (Nat.zero_le _))
  refine h.cheap_fill i lo.iso (blur_recipe W) (c := low) ?_
    (lo.ne.mono fun hn ↦ blur_fill W g i p hn)
  unfold low
  ugrow [N_one,h.lower]

theorem cheap_wide (b : Band Λ k) :
    valAt p.1 (atCap W g i k p (width k 0)) ≲[faint] tolerance * A^2 := by
  refine h.cheap_fill i (b.cap 0) (cap_recipe W b.ne W.k)
    (c := k/(k*width k 0)^2) ?_ ?_
  · simp only [width, two, pow_zero, div_one]
    ugrow [b.high,b.pos,h.lower,N_one,kap_power]
  · filter_upwards [b.ne,b.width_pos 0] with m hk hr
    exact (Sym.mk k p.2).endpoint W (perturb g) i hk hr.ne'

theorem base_pd (b : Band Λ k) (hy : Ev (y ∈ bank)) (d : I4) :
    valAt y (P d • atBase W g i k p) ≲[faint] k^2 * tolerance := by
  let U : Hy Weights := fun e ↦ (Sym.mk k e).baseW W
  have eq : Ev (valAt y (P d • atBase W g i k p) =
      k * valAt y (P d • filling g i k U p.2)) :=
    b.ne.mono fun hk ↦ by
      rw [atBase, (Sym.mk k p.2).base_eq W _ _ hk, smul_comm (P d), map_smul]; rfl
  have hpd : valAt y (P d • filling g i k U p.2) ≲[faint] k * tolerance :=
    h.toLicensed.filling_PD b.iso (p := (y,p.2)) h.norm hy (base_recipe W) d i
  ugrow [eq,hpd]

theorem cheap_narrow (b : Band Λ k) :
    valAt p.1 (atCap W g i k p (width k (nr k)) - atBase W g i k p)
      ≲[faint] tolerance * A^2 := by
  have pr := proj_size h.norm
  have wp := b.width_pos (nr k)
  have last := b.width_last
  have ha : Ev (‖width k (nr k) • proj p.2‖ ≤ 0.000002) := by
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [b.fast,b.pos,pr,wp,last]
  refine Budget.Bound.trans (tiny_error W.mass ha (fun y hy d ↦ h.base_pd W i b hy d) h.plus_mem) ?_
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [b.one,pr,wp,last,h.one_le]

theorem caps (b : Band Λ k) :
    Fixes Λ A p (capsFix W g i k) (atBase W g i k p) := by
  have all := Fixes.steps (Λ := Λ) (A := A) (p := p) (nr k) b.nr_count
    (fun j ↦ atCap W g i k p (width k j)) (u := fun j ↦ capFix W g i k (width k (j+1)))
    (fun j _ ↦ by simpa only [width_succ] using h.cap W i (b.cap (j+1)))
  refine all.adjust (Budget.Bound.trans (.of_abs_le ?_)
    ((h.cheap_wide W i b).sub (h.cheap_narrow W i b)))
  exact .of_forall (by intro; rw [← map_sub]; exact le_of_eq (by congr 2; abel))

theorem blur_step (b : Band Λ k) :
    Fixes Λ A p (bandFix W g i k)
      (atBlur W g i p k⁻¹ - atBlur W g i p (2*k⁻¹)) :=
  ((h.iso W i b).add (h.caps W i b)).congr (.of_forall (sub_add_cancel ..))

/-- Phase correction has all value, derivative and transport estimates. -/
theorem solve_fixes (hn : Enough n) :
    Fixes Λ A p (solve W Λ g i) (target (perturb g) p.2 i) := by
  have all := Fixes.steps (Λ := Λ) (A := A) (p := p) (nk Λ) h.nk_count
    (fun j ↦ atBlur W g i p (rung j)⁻¹) (u := fun j ↦ bandFix W g i (rung (j+1)))
    (fun j hj ↦ by
      simpa only [rung_succ] using h.blur_step W i (h.band (i := j+1) hj))
  have top : valAt p.1 (atBlur W g i p (rung (nk Λ))⁻¹ - target (perturb g) p.2 i)
      ≲[faint] tolerance * A^2 :=
    (h.cutoff hn W h.plus_mem h.rad i).trans (by ugrow [h.one_le])
  refine all.adjust (Budget.Bound.trans (.of_abs_le ?_) ((h.cheap_low W i).sub top))
  exact .of_forall (by intro; rw [← map_sub, rung_zero]; exact le_of_eq (by congr 2; abel))

end Pose

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.FL
