module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Chart.SharpAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sharp Sobolev rescaling

Implementation of `Cyl.DilationAPI` and `Render.High.Chart.SharpAPI`.
See those files for the intended application.
The coefficient matrix K(i,j) of the masked rescaling is given by
the Fourier transform of the mask at ξᵢ - a ξⱼ, so decays rapidly
away from the rescaling graph. For unweighted L² we have sharp
control by change of variables (volume of the support counts only
once on both sides). To obtain sharp control to leading order in
Hˢ, we then only need nonsharp bounds for
`sob s * K - a ^ s * K * sob s` (operator products)
from Hˢ⁻¹ to L² -- an elementary Schur estimate by rapid decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace Cyl.Dilation

open Micro Set MeasureTheory
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {a A : ℝ} {η : V n → ℝ}

theorem kernel_decay (hη : Mask η) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a (i j : Λ n),
      ‖cutScaleK a η i j‖ ≤ C * brk (freq i - a • freq j) ^ s := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-s)
  let f := Complex.ofReal ∘ η
  have hc : ContDiff ℝ k f :=
    Complex.ofRealCLM.contDiff.comp (hη.smooth.of_le (WithTop.coe_le_coe.mpr le_top))
  have hs : HasCompactSupport f :=
    HasCompactSupport.comp_left hη.annular.compact Complex.ofReal_zero
  -- As in integrable_ft_of_integrable.
  obtain ⟨B, hB⟩ := ((List.finite_length_le (Fin n) k).image (fun l => ∫ x, ‖pds l f x‖)).bddAbove
  have hb (l : List (Fin n)) (hl : l.length ≤ k) :
      ∫ x, ‖pds l f x‖ ≤ |B| * 1⁻¹ ^ l.length := by
    rw [inv_one, one_pow, mul_one]
    exact (hB ⟨l, hl, rfl⟩).trans (le_abs_self _)
  refine ⟨(1 + n) ^ k * |B|, by positivity, fun a i j => ?_⟩
  let ξ := freq i - a • freq j
  change ‖ft f ξ‖ ≤ _ * brk ξ ^ s
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_brk ξ) (neg_le.mpr hk.le)) (by positivity))
  rw [Real.rpow_neg (brk_pos _).le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (brk_pos _) _)]
  simpa only [one_smul, Fintype.card_fin] using
    norm_ft_decay_of_integrable one_pos hc (integrable_pds hc hs) hb ξ

/-! ## Gain a derivative commuting the Sobolev weight -/

theorem pow_diff {x y r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hx : x ∈ Icc (r / C) (C * r)) (hy : y ∈ Icc (r / C) (C * r)) (s : ℝ) :
    |x ^ s - y ^ s| ≤ |s| * (C ^ |s - 1| * r ^ (s - 1)) * |x - y| := by
  refine (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => z ^ s) (f' := fun z => s * z ^ (s - 1)) ?_ ?_ hy hx
  · intro z hz
    exact (Real.hasDerivAt_rpow_const (.inl
      ((div_pos hr hC).trans_le hz.1).ne')).hasDerivWithinAt
  · intro z hz
    have hp := (div_pos hr hC).trans_le hz.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_mul_of_le hp hr hz.2
      ((div_le_iff₀' hC).mp hz.1) _) (abs_nonneg _)

theorem abs_brk_dilation (ha : 0 < a) (y : V n) :
    |brk (a • y) - a * brk y| ≤ 1 + a := by
  have he : brk (a • y) ^ 2 - (a * brk y) ^ 2 = 1 - a ^ 2 := by
    simp only [mul_pow, brk_sq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  have h := brk_nonneg (a • y)
  have h' := mul_nonneg ha.le (brk_nonneg y)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + a)
  refine (mul_le_mul_of_nonneg_right (add_le_add (one_le_brk (a • y))
    (le_mul_of_one_le_right ha.le (one_le_brk y))) (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (add_nonneg h h'), ← abs_mul, ← sq_sub_sq, he,
    show 1 - a ^ 2 = (1 + a) * (1 - a) from by rw [← sq_sub_sq, one_pow],
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + a)]
  exact mul_le_mul_of_nonneg_left (by simpa [abs_of_pos ha] using abs_sub 1 a) (by positivity)

/-- Compare weights at frequencies near the rescaling graph.
Both bracket arguments to the power function are comparable to `brk y` up to a
factor linear in `brk (x - a • y)`. Their difference is also at most linear; then
use the mean value estimate `pow_diff`. -/
theorem weight_diff (hA : 1 ≤ A) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc A⁻¹ A, ∀ x y : V n,
      |brk x ^ s - a ^ s * brk y ^ s| ≤
        C * brk (x - a • y) ^ (|s - 1| + 1) * brk y ^ (s - 1) := by
  have hp : 0 < A := one_pos.trans_le hA
  refine ⟨|s| * (A * 2) ^ |s - 1| * (1 + (1 + A)), by positivity, fun a ha x y => ?_⟩
  let z := a • y
  let D := brk (x - z)
  let C := A * (2 * D)
  have hD : 0 < D := brk_pos _
  have hrev : brk (z - x) = D := by rw [← neg_sub, brk_neg]
  have hap := (inv_pos.mpr hp).trans_le ha.1
  have hC : A ≤ C := le_mul_of_one_le_right hp.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_brk _))
  have hCp := hp.trans_le hC
  have hx : brk x ∈ Icc (brk y / C) (C * brk y) := by
    have hl : brk z ≤ A * brk y :=
      brk_smul_le hA ((abs_of_pos hap).trans_le ha.2) _
    have hu : brk y ≤ A * brk z := by
      have h : a⁻¹ • z = y := inv_smul_smul₀ hap.ne' y
      rw [← h]
      apply brk_smul_le hA
      rw [abs_of_pos (inv_pos.mpr hap), inv_le_comm₀ hap hp]
      exact ha.1
    constructor
    · rw [div_le_iff₀' hCp, show C = A * (2 * D) from rfl, mul_assoc, ← hrev]
      exact hu.trans (mul_le_mul_of_nonneg_left (brk_mul_le z x) hp.le)
    · rw [show C = A * (2 * D) from rfl, mul_comm A, mul_assoc]
      exact (brk_mul_le x z).trans (mul_le_mul_of_nonneg_left hl
        (mul_nonneg (by norm_num) hD.le))
  have hy : a * brk y ∈ Icc (brk y / C) (C * brk y) := by
    rw [div_eq_inv_mul]
    exact ⟨mul_le_mul_of_nonneg_right
      ((inv_anti₀ hp hC).trans ha.1) (brk_nonneg _),
      mul_le_mul_of_nonneg_right (ha.2.trans hC) (brk_nonneg _)⟩
  have hdz : |brk x - brk z| ≤ D := by
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    constructor
    · simpa using brk_add_le (x - z) z
    · rw [← hrev]
      simpa using brk_add_le (z - x) x
  have hd : |brk x - a * brk y| ≤ (1 + (1 + A)) * D := by
    rw [add_mul, one_mul]
    apply (abs_sub_le _ (brk z) _).trans
    apply add_le_add hdz ((abs_brk_dilation hap y).trans ?_)
    exact (add_le_add le_rfl ha.2).trans (le_mul_of_one_le_right
      (by positivity) (one_le_brk _))
  have hr := brk_pos y
  rw [← Real.mul_rpow hap.le hr.le]
  refine (pow_diff hr hCp hx hy s).trans ?_
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [show C = A * 2 * D from (mul_assoc ..).symm,
    Real.mul_rpow (by positivity) hD.le, Real.rpow_add hD, Real.rpow_one]
  ac_rfl

/-- Schur test for off-graph decay. For a row or column sum, compare
distances to the closest point on a (finite piece of a) lattice. -/
theorem schur_decay (hA : 1 ≤ A) {t : ℝ} (ht : t < -(n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, A⁻¹ ≤ a →
      Schur (fun i j : Λ n => brk (freq i - a • freq j) ^ t) C := by
  have hp := one_pos.trans_le hA
  let b := A * 2
  have hb : 0 < b := by unfold b; positivity
  let C := radialC n t / b ^ t
  have hC : 0 ≤ C := div_nonneg (radialC_nonneg ..) (by positivity)
  have row (a : ℝ) (ha : A⁻¹ ≤ a) (x : V n) (S : Finset (Λ n)) :
      ∑ j ∈ S, brk (x - a • freq j) ^ t ≤ C := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rwa [Finset.sum_empty]
    have hap := (inv_pos.mpr hp).trans_le ha
    obtain ⟨k, -, hk⟩ := S.exists_min_image (fun j => brk (x - a • freq j)) hS
    let τ : Λ n ↪ Λ n := ⟨(· - k), sub_left_injective⟩
    apply (le_div_iff₀' (by positivity : 0 < b ^ t)).mpr
    apply le_trans _ (sum_sob_le ht (S.map τ))
    rw [Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Real.mul_rpow hb.le (brk_nonneg _), sob_apply]
    refine Real.rpow_le_rpow_of_nonpos (brk_pos _) ?_ (ht.le.trans (by simp))
    have eq : freq (τ j) = a⁻¹ • ((x - a • freq k) - (x - a • freq j)) := by
      rw [sub_sub_sub_cancel_left, ← smul_sub, inv_smul_smul₀ hap.ne']
      exact freq_sub j k
    have hu : |a⁻¹| ≤ A := by
      rw [abs_of_pos (inv_pos.mpr hap), inv_le_comm₀ hap hp]; exact ha
    rw [eq]
    apply (brk_smul_le hA hu _).trans
    unfold b
    rw [mul_assoc, two_mul]
    exact mul_le_mul_of_nonneg_left
      ((brk_sub_le ..).trans (add_le_add (hk j hj) le_rfl)) hp.le
  refine ⟨C, hC, fun a ha => Schur.of_row_col
    (fun _ _ => Real.rpow_nonneg (brk_nonneg _) _) hC
    (fun i => row _ ha _) (fun j S => ?_)⟩
  apply le_trans _ (row 1 (by simpa using inv_anti₀ one_pos hA) (a • freq j) S)
  exact Finset.sum_le_sum fun _ _ => by rw [← neg_sub, brk_neg, one_smul]

/-- Matrix of the commutator (with scaling factor on second term). -/
def commK (a : ℝ) (η : V n → ℝ) (s : ℝ) (i j : Λ n) : ℂ :=
  ((sob s i - a ^ s * sob s j : ℝ) : ℂ) * cutScaleK a η i j

theorem comm_bd (hη : Mask η) (s : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc A⁻¹ A, Bd (sob (s - 1)) 1 (liftK (commK a η s)) C := by
  let t := -(n : ℝ) - 1
  let d := |s - 1| + 1
  obtain ⟨R, hR, hr⟩ := schur_decay hA (show t < -(n : ℝ) from sub_lt_self _ one_pos)
  obtain ⟨C, hC, hc⟩ := weight_diff (n := n) hA s
  obtain ⟨B, hB, hb⟩ := kernel_decay hη (t - d)
  refine ⟨C * B * R, by positivity, fun a ha =>
    Bd.of_schur (byRows_liftK _) ((hr _ ha.1).mul (mul_nonneg hC hB)) (fun i j => ?_)⟩
  rw [mat_liftK, commK, Wt.one_apply, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  let r := brk (freq i - a • freq j)
  have hp : 0 < r := brk_pos _
  have h : |sob s i - a ^ s * sob s j| ≤ C * r ^ d * sob (s - 1) j := hc a ha _ _
  refine (mul_le_mul h (hb a i j) (norm_nonneg _) ((abs_nonneg _).trans h)).trans_eq ?_
  have e : r ^ d * r ^ (t - d) = r ^ t := by rw [← Real.rpow_add hp, add_sub_cancel]
  change _ * (B * r ^ (t - d)) = C * B * r ^ t * _
  rw [← e]
  ac_rfl

theorem weight_split (s : ℝ) (x : Arr (Λ n)) :
    weightOp (sob s) (liftK (cutScaleK a η) x) =
      ((a ^ s : ℝ) : ℂ) •
        liftK (cutScaleK a η) (weightOp (sob s) x) + liftK (commK a η s) x := by
  funext i
  rw [weightOp_apply, liftK, Pi.add_apply, Pi.smul_apply, liftWith_apply, liftWith_apply,
    liftWith_apply, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
  refine congrArg hsum (funext fun j => ?_)
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    commK, Complex.ofReal_sub, Complex.ofReal_mul, weightOp_apply]
  ring

theorem sharp_bd (ha : 0 < a) {s C M : ℝ}
    (hK : Bd 1 1 (liftK (cutScaleK a η)) (M * a ^ (-(n / 2 : ℝ))))
    (hc : Bd (sob (s - 1)) 1 (liftK (commK a η s)) C)
    {x : Arr (Λ n)} {r₁ r₂}
    (hx : Ball (sob s) x r₁) (hx' : Ball (sob (s - 1)) x r₂) :
    Ball (sob s) (liftK (cutScaleK a η) x) (M * a ^ (s - n / 2) * r₁ + C * r₂) := by
  rw [← one_mul (sob s), ← ball_weightOp_iff, weight_split]
  apply Ball.add _ (hc.ap hx')
  have h := (hK.ap hx.weight).smul ((a ^ s : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos ha s).le,
    ← mul_assoc, mul_left_comm (a ^ s) M, ← Real.rpow_add ha] at h
  rwa [sub_eq_add_neg]

/-! ## Change of variables -/

section
open scoped FastInstances FastInstances.Normed

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem continuous_cutScale (h : Portal a η) {f : V n → E} (cf : Continuous f) :
    Continuous (cutScale a η f) :=
  (h.mask.contDiff_cutScale bot_le _ (contDiff_zero.mpr cf)).continuous

theorem unfold_integral (h : Portal a η) (B : E → F → G) (hz : ∀ y, B 0 y = 0)
    {f : V n → E} {g : V n → F} (pg : TPer g) :
    (∫ x, B (cutScale a η f x) (g x) ∂tvol) =
      ∫ x, B (η x • f (a • x)) (g x) := by
  have hp : TPer (fun x => B (cutScale a η f x) (g x)) :=
    fun x k => by dsimp only; rw [tPer_cutScale _ _ _ x k, pg _ _]
  rw [← hp.integral_ball 0]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.ball 0 (1 / 2)) ?_)
  · refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [cutScale_eq _ _ _ (mem_ball_zero_iff.mp hx)]
  · intro x hx
    have : η x = 0 := by
      by_contra he
      exact hx (mem_ball_zero_iff.mpr
        ((h.mask.region (subset_tsupport η he)).2.trans (by norm_num)))
    rw [this, zero_smul, hz]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fold_integral (h : Portal a η) (B : E → F → G)
    (hl : ∀ y, B 0 y = 0) (hr : ∀ x, B x 0 = 0)
    (hs : ∀ (r : ℝ) x y, B (r • x) y = B x (r • y))
    {f : V n → E} {g : V n → F} (pf : TPer f) (pg : TPer g) :
    (∫ x, B (cutScale a η f x) (g x) ∂tvol) =
      (a ^ n)⁻¹ • ∫ x, B (f x) (cutScale a⁻¹ (revMask a η) g x) ∂tvol := by
  rw [unfold_integral h B hl pg, unfold_integral h.rev (fun y x => B x y) hr pf]
  have e := Measure.integral_comp_smul volume
    (fun x => B (f x) (revMask a η x • g (a⁻¹ • x))) a
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    abs_of_pos (inv_pos.mpr (pow_pos h.pos _))] at e
  rw [← e]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [hs, inv_smul_smul₀ h.pos.ne', revMask_apply h.pos.ne']

variable {M : ℝ}

theorem energy (h : Portal a η) (hm : ∀ y, |η y| ≤ M)
    {f : V n → E} (pf : TPer f) (cf : Continuous f) :
    (∫ x, ‖cutScale a η f x‖ ^ 2 ∂tvol) ≤
      (a ^ n)⁻¹ * (M ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂tvol) := by
  simp only [sq]
  rw [fold_integral h (fun u v => ‖u‖ * ‖v‖)
    (fun _ => by rw [norm_zero, zero_mul]) (fun _ => by rw [norm_zero, mul_zero])
    (fun _ _ _ => by rw [norm_smul, norm_smul, mul_assoc, mul_left_comm])
    pf (tPer_cutScale a η f), smul_eq_mul, ← integral_const_mul (M * M)]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (pow_pos h.pos n)).le
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (integrable_tvol (continuous_const.mul (cf.norm.mul cf.norm))) (.of_forall fun x => ?_)
  dsimp only
  rw [h.rev.cutScale_cutScale, cutScale_apply, mul_inv_cancel₀ h.pos.ne', one_smul,
    tPer_wrap pf, norm_smul, revMask, norm_mul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (abs_nonneg _) (hm _)) (mul_self_nonneg _)

/-! ## Identification of the matrix -/

theorem matrix (h : Portal a η) (i j : Λ n) :
    analyze (cutScale a η (osc j)) i = cutScaleK a η i j := by
  rw [analyze_eq (integrable_tvol (continuous_cutScale h (continuous_osc j))),
    unfold_integral h (fun u v : ℂ => v * u) (fun _ => mul_zero _) (tper_osc (-i)),
    cutScaleK, ft]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, Complex.real_smul, mul_comm (η x : ℂ), ← mul_assoc]
  congr 1
  rw [osc, osc, ← cis_add, freq_neg, neg_dotProduct, dotProduct_smul,
    sub_dotProduct, smul_dotProduct, neg_sub, sub_eq_neg_add]

theorem analysis_sum (h : Portal a η) {f : V n → ℂ} (pf : TPer f) (cf : Continuous f)
    (i : Λ n) :
    HasSum (fun j => cutScaleK a η i j * analyze f j) (analyze (cutScale a η f) i) := by
  -- Pull the test to the other side and apply Parseval.
  let g := cutScale a⁻¹ (revMask a η) (osc i)
  have cg : Continuous g := continuous_cutScale h.rev (continuous_osc i)
  have key {u : V n → ℂ} (pu : TPer u) (cu : Continuous u) :
      HasSum (fun j => (a ^ n)⁻¹ • (conj (analyze g j) * analyze u j))
        (analyze (cutScale a η u) i) := by
    rw [analyze_eq (integrable_tvol (continuous_cutScale h cu))]
    simp only [← conj_osc]
    rw [fold_integral h (fun x y => conj y * x)
      (fun _ => mul_zero _) (fun _ => by rw [map_zero, zero_mul])
      (fun _ _ _ => by simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]; ac_rfl)
      pu (tper_osc i)]
    exact (hasSum_analyze_pair (memLp_tvol cg _) (memLp_tvol cu _)).const_smul _
  -- Specialize to one mode to identify coefficients.
  have id (j) : cutScaleK a η i j = (a ^ n)⁻¹ • conj (analyze g j) := by
    rw [← matrix h, ← (key (tper_osc j) (continuous_osc j)).tsum_eq,
      analyze_osc, tsum_eq_single j]
    · simp [Micro.unit]
    · intro k hk
      simp [Micro.unit, hk]
  exact (key pf cf).congr_fun fun j => by rw [id, smul_mul_assoc]

theorem analysis_lift (h : Portal a η) {f : V n → ℂ} (pf : TPer f) (cf : Continuous f) :
    liftK (cutScaleK a η) (analyze f) = analyze (cutScale a η f) :=
  funext fun i => produces_liftK _ i _ _ (analysis_sum h pf cf i)

/-- Sharp bound on the matrix as a bare ℓ² operator. By the finite test
criterion, suffices to check for trigonometric polynomials. There the Fourier
coefficient identity allows us to just invoke the physical-space calculation. -/
theorem l2_bd (h : Portal a η) (hm : ∀ y, |η y| ≤ M) :
    Bd 1 1 (liftK (cutScaleK a η)) (M * a ^ (-(n / 2 : ℝ))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0)
  have ha := h.pos
  apply Bd.of_test (byRows_liftK _)
  intro x hfin hx
  have cf := continuous_synth hfin.summable
  have pf := tper_synth x
  rw [← analyze_synth hfin.summable] at hx ⊢
  rw [analysis_lift h pf cf, ball_analyze_iff (memLp_tvol (continuous_cutScale h cf) _)]
  have he := ((ball_analyze_iff (memLp_tvol cf _)).mp hx).2
  rw [one_pow] at he
  refine ⟨by positivity, (energy h hm pf cf).trans ?_⟩
  rw [mul_pow, sq (a ^ _), ← Real.rpow_add ha,
    ← neg_add, add_halves, Real.rpow_neg ha.le, Real.rpow_natCast, mul_comm (M ^ 2) (_⁻¹)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) he) (by positivity)

/-! ## Dilation API -/

theorem tor_bound (h : Portal a η) (hm : ∀ y, |η y| ≤ M)
    {s C : ℝ} (hc : Bd (sob (s - 1)) 1 (liftK (commK a η s)) C)
    {f : V n → E} {r₁ r₂} (h₁ : TorBall (sob s) f r₁) (h₂ : TorBall (sob (s - 1)) f r₂) :
    TorBall (sob s) (cutScale a η f) (M * a ^ (s - (n : ℝ) / 2) * r₁ + C * r₂) := by
  refine ⟨tPer_cutScale _ _ _, continuous_cutScale h h₁.continuous, ?_, fun L => ?_⟩
  · exact add_nonneg (mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hm 0))
      (Real.rpow_pos_of_pos h.pos _).le) h₁.nonneg) (mul_nonneg hc.nonneg h₂.nonneg)
  · let P := Complex.ofRealCLM.comp L
    have pp : TPer (P.toLinearMap ∘ f) := fun x k => congrArg P (h₁.per x k)
    have cp := P.continuous.comp h₁.continuous
    change Ball _ (analyze (P.toLinearMap ∘ cutScale a η f)) _
    rw [← cutScale_map, ← analysis_lift h pp cp,
      mul_add, mul_left_comm ‖L‖ (_ * _), mul_left_comm ‖L‖ C]
    exact sharp_bd h.pos (l2_bd h hm) hc (h₁.bound L) (h₂.bound L)

public theorem makeDilationAPI : DilationAPI where
  dilatePair h B _ _ pf pg _ _ :=
    fold_integral h (fun u v => B u v)
      (fun _ => by rw [B.map_zero]; rfl) (fun _ => (B _).map_zero)
      (fun _ _ _ => by rw [B.map_smul, (B _).map_smul]; rfl) pf pg
  analyze_cutScale := analysis_sum
  cutScaleK_bound := kernel_decay
  cutScale_bound := by
    intro n η hη M hm s A hA
    obtain ⟨C, hC, hc⟩ := comm_bd hη s (le_max_left 1 A)
    refine ⟨C, hC, ?_⟩
    intro a h ha E _ _ _ _ _ h₁ h₂
    exact tor_bound h hm (hc a
      ⟨(inv_anti₀ hA (le_max_right 1 A)).trans ha.1, ha.2.trans (le_max_right _ _)⟩) h₁ h₂

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cyl.Dilation.makeDilationAPI

end Cyl.Dilation
end

/-! ## Sharp crop and lift

Applying the dilation estimate in dimension 4. The exponent governing the
ratio of the leading Sobolev norms is `t := s - 2`. A homogeneous radial
weight of exponent `t` compensates for the leading scaling factor,
leaving constants estimated solely on the *fixed* spot band.
-/

namespace Render.High.Chart.Lift

open Cyl Micro Set
open scoped ContDiff

variable {s a C : ℝ}

theorem transfer [DilationAPI] {m : V 4 → ℝ} (h : Portal a m)
    (hb : ∀ x, |m x| * a ^ (s - 2) ≤ C) :
    ∃ D > 0, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : V 4 → E} {r u}, TorBall (sob s) f r → TorBall (sob (s - 1)) f u →
      TorBall (sob s) (cutScale a m f) (C * r + D * u) := by
  have ha := Real.rpow_pos_of_pos h.pos (s - 2)
  have hp := h.pos.trans_le (le_max_left a a⁻¹)
  obtain ⟨D, hD, hd⟩ := cutScale_bound h.mask (fun x => (le_div_iff₀ ha).mpr (hb x)) s hp
  refine ⟨D + 1, by positivity, ?_⟩
  intro E _ _ f r u hr hu
  apply (hd h ⟨(inv_le_comm₀ hp h.pos).mpr (le_max_right ..), le_max_left ..⟩ hr hu).mono
  rw [show (↑(4 : ℕ) : ℝ) / 2 = 2 by norm_num, div_mul_cancel₀ _ ha.ne']
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hu.nonneg)

def weight (t : ℝ) (x : V 4) : ℝ := rad x ^ t

theorem weight_nonneg (t : ℝ) (x) : 0 ≤ weight t x :=
  Real.rpow_nonneg (rad_nonneg _) _

theorem weight_smooth (t : ℝ) (x) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (weight t) x :=
  (contDiffAt_rad hx).rpow_const_of_ne (rad_eq_zero.not.mpr hx)

theorem weight_dy (t : ℝ) (j : ℤ) (x) :
    weight t (dy j x) = (2 ^ j : ℝ) ^ t * weight t x := by
  rw [weight, rad_dy, Real.mul_rpow (by positivity) (rad_nonneg _)]
  rfl

theorem weight_bound {m : V 4 → ℝ} (h : Mask m) (t : ℝ) :
    ∃ C > 0, ∀ x, |m x| * weight t x ≤ C := by
  have hm := h.mul_off (weight_smooth t)
  obtain ⟨C, hc⟩ := HasCompactSupport.exists_bound_of_continuous
    hm.annular.compact hm.smooth.continuous
  refine ⟨max C 1, one_pos.trans_le (le_max_right ..), fun x => ?_⟩
  have h := hc x
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg t x)] at h
  exact h.trans (le_max_left ..)

variable (w : ℕ)

theorem cutScale_look {E : Type} [AddCommMonoid E] [Module ℝ E] (j k : ℤ)
    {m : V 4 → ℝ} (h : Portal (2 ^ k) m)
    (p : V 4 → ℝ) (f : V 4 → E) :
    cutScale (2 ^ k) m (look j p f) =
      look (j + k) (fun x => m x * p (dy k x)) f := by
  funext x
  rw [look_apply, cutScale_apply, mul_smul, dy_add]
  by_cases hx : m (wrap x) = 0
  · rw [hx, zero_smul, zero_smul]
  rw [look_eq _ _ _ ((h.small (subset_tsupport _ hx)).trans (by norm_num))]
  rfl

/-! ### Input -/

/-- To extract a crop with `wsrc`, start from the ordinary spot at the
corresponding dyadic scale. Resize it (`a = 2^B`) using this mask. -/
def crop (s : ℝ) (x : V 4) : ℝ :=
  spotOut (dy (B w) x) * weight (s - 2) x

theorem portal_crop (s : ℝ) : Portal (2 ^ B w) (crop w s) := by
  let a : ℝ := 2 ^ B w
  have ha : 1 ≤ a :=
    one_le_zpow₀ (by norm_num) (by unfold B; positivity)
  have hp := (mask_spotOut (n := 4)).portal
    (inv_pos.mpr (one_pos.trans_le ha)) (inv_le_one_of_one_le₀ ha)
  have h := hp.rev
  unfold revMask at h
  rw [inv_inv] at h
  exact h.mul_off (weight_smooth _)

theorem crop_input (s : ℝ) :
    (fun x => crop w s x * spotIn (dy (B w) x)) = wsrc w s := by
  funext x
  rw [crop, mul_right_comm, spotOut_mul_spotIn, wsrc, src]
  change σ w x * _ = _
  by_cases hx : x = 0
  · rw [hx, (mask_σ w).at_zero, zero_mul, zero_mul, mul_zero]
  rw [weight, Real.rpow_sub (rad_pos_iff.mpr hx), Real.rpow_two,
    div_eq_mul_inv, mul_left_comm]

theorem input [DilationAPI] (s : ℝ) : ∃ C > 0, ∀ w : ℕ, ∃ D > 0,
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E} {r u},
      LocBall (sob s) f r → LocBall (sob (s - 1)) f u →
      ∀ j, TorBall (sob s) (look j (wsrc w s) f) (C * r + D * u) := by
  obtain ⟨C, hC, hc⟩ := weight_bound mask_spotOut (s - 2)
  refine ⟨C, hC, fun w => ?_⟩
  have h := portal_crop w s
  obtain ⟨D, hD, hd⟩ := transfer (C := C) (s := s) h fun x => by
    rw [crop, abs_mul, abs_of_nonneg (weight_nonneg ..), mul_assoc,
      mul_comm (weight ..), ← weight_dy]
    exact hc _
  refine ⟨D, hD, ?_⟩
  intro E _ _ f r u hr hu j
  have hb := hd (hr.bound (j - B w)) (hu.bound _)
  rw [spot, cutScale_look _ _ h, sub_add_cancel, crop_input] at hb
  exact hb

/-! ### Lift -/

def outer (s : ℝ) (x : V 4) : ℝ := coat w x * weight (-(s - 2)) x

theorem outer_mul (s : ℝ) (x) : outer w s x * wout w s x = ret w x := by
  rw [wout, ret, mul_left_comm _ (γ w x)]
  by_cases hx : γ w x = 0
  · rw [hx, zero_mul, zero_mul]
  have h := subset_tsupport _ hx
  have hc : coat w x = 1 := (coat_on_γ h).self_of_nhds
  have hp := rad_pos_iff.mpr (supp_γ h).1
  rw [outer, hc, one_mul, weight, ← Real.rpow_add hp,
    neg_sub, sub_add_cancel, Real.rpow_two]

/-- To return through `ret`, we want to estimate the spot at scale 0.
For each overlapping scale j, we control a crop with `wout`; resize it
(`a = 2^(-j)`) with this mask to get the spot of that piece. -/
def liftMask (s : ℝ) (j : ℤ) (x : V 4) : ℝ :=
  spotIn x * outer w s (dy (-j) x)

theorem portal_liftMask (s : ℝ) (j : ℤ) : Portal (2 ^ (-j)) (liftMask w s j) :=
  portal_mul (by positivity) mask_spotIn ((mask_coat w).mul_off (weight_smooth _))

theorem lift_id {E : Type} [AddCommMonoid E] [Module ℝ E] (s : ℝ) (j : ℤ) (v : V 4 → E) :
    cutScale (2 ^ (-j)) (liftMask w s j) (look 0 (wout w s) v) =
      spot 0 (patch j (ret w) v) := by
  rw [cutScale_look _ _ (portal_liftMask w s j), zero_add, spot]
  funext x
  rw [look_apply, look_apply, liftMask, mul_assoc, outer_mul, mul_smul,
    dy_zero, patch_apply]

theorem lift_le (hc : ∀ x, |spotIn x| * weight (-(s - 2)) x ≤ C) (j : ℤ) (x) :
    |liftMask w s j x| * ((2 ^ (-j) : ℝ) ^ (s - 2)) ≤ C := by
  have hp : (0 : ℝ) < 2 ^ (-j) := by positivity
  obtain ⟨h₀, h₁⟩ := (cut_coat w).bound (dy (-j) x)
  rw [liftMask, outer, abs_mul, abs_mul, abs_of_nonneg h₀,
    abs_of_nonneg (weight_nonneg ..), weight_dy,
    mul_assoc, mul_assoc, mul_right_comm (_ ^ (-(s - 2))),
    ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, one_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (weight_nonneg ..) h₁) (abs_nonneg _)).trans (hc x)

def indices : Finset ℤ := Finset.Icc (-6) (2 * B w)

theorem card_indices : ((indices w).card : ℝ) ≤ 519 * (w + 1) := by
  have h : (indices w).card ≤ 519 * (w + 1) := by
    rw [indices, B, Int.card_Icc]
    omega
  exact_mod_cast h

theorem overlap {x : V 4} (hx : spotIn x ≠ 0) (j : ℤ)
    (hj : ret w (dy (-j) x) ≠ 0) : j ∈ indices w := by
  have hz : γ w (dy (-j) x) ≠ 0 := left_ne_zero_of_mul hj
  obtain ⟨h₀, h₁, h₂⟩ := support_spotIn hx
  obtain ⟨h₃, h₄⟩ := (supp_γ (subset_tsupport _ hz)).2
  rw [ell_dy h₀, shift_neg, ← sub_eq_add_neg] at h₃ h₄
  have hs : StrictMono shift :=
    fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) (Real.log_pos (by norm_num))
  rw [indices, Finset.mem_Icc, ← hs.le_iff_le, ← hs.le_iff_le (a := j)]
  refine ⟨h₁.trans (sub_nonpos.mp h₄), ?_⟩
  rw [two_mul, shift_add]
  have hn : ell x ≤ 0 := h₂.trans ((hs (show (-3 : ℤ) < 0 by decide)).le.trans_eq shift_zero)
  rw [depth] at h₃
  linarith only [hn, h₃]

theorem spot_sum {E : Type} [AddCommMonoid E] [Module ℝ E] (i) (v : ℤ → V 4 → E) :
    spot i (patchSum (ret w) v) =
      ∑ j ∈ indices w, spot 0 (patch j (ret w) (v (j + i))) := by
  have h := (mask_ret w).annular
  rw [← map_sum, ← zero_add i, ← spot_recenter, recenter_patchSum h, zero_add]
  refine look_congr _ fun y hy => ?_
  rw [dy_zero, patchSum_eq h _ (overlap w hy), Finset.sum_apply]

public theorem makeSharpAPI [DilationAPI] : SharpAPI where
  look_bound := input
  ret_bound s := by
    obtain ⟨C, hC, hc⟩ := weight_bound mask_spotIn (-(s - 2))
    refine ⟨519 * C, by positivity, fun w => ?_⟩
    choose D hD hd using fun j => transfer (portal_liftMask w s j) (lift_le w hc j)
    refine ⟨1 + ∑ j ∈ indices w, D j,
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hD j).le), ?_⟩
    intro E _ _ v r u hr hu
    refine ⟨patchSum_at_zero (mask_ret w).annular _, fun i => ?_⟩
    rw [spot_sum]
    have hb (j) : TorBall (sob s) (spot 0 (patch j (ret w) (v (j + i))))
        (C * r + D j * u) := by
      rw [← lift_id w s]
      exact hd j (hr _) (hu _)
    apply (TorBall.sum (fun j _ => hb j)).mono
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    apply add_le_add
    · rw [← mul_assoc, mul_right_comm 519]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (card_indices w) hC.le) (hr 0).nonneg
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hu 0).nonneg

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.High.Chart.Lift.makeSharpAPI

end Render.High.Chart.Lift

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
