module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.Analysis.VectorCalculus.IntegrationByParts
public import OAI.Analysis.VectorCalculus.Identities
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import OAI.Analysis.Fourier.WeightedSobolev.FourierCoefficients

/-!
# Testing momentum in space

Spatial integration by parts identities, including energy testing localized by
a cutoff. We use real fields throughout. No time evolution assumptions here.
We also give the classical GN estimate used e.g. with cutoffs.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory
open scoped ContDiff

namespace VectorCalculus
open scoped FastVector FastNormed

variable {d : ℕ}

lemma integrable_norm_sq {F : Type*} [NormedAddCommGroup F] {f : V d → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport (by
    simp only [sq]
    exact hc.norm.mul_right)

namespace Energy

/-! ## Pairings -/

def pair (f g : V d → V d) := ∫ x, dot (f x) (g x)

section

lemma pair_comm (f g : V d → V d) : pair f g = pair g f :=
  integral_congr_ae (.of_forall fun _ => dot_comm ..)

variable {φ f g : V d → V d} {p : V d → ℝ}

lemma integrable_dot (hc : HasCompactSupport φ) (hφ : Continuous φ) (hf : Continuous f) :
    Integrable (fun x => dot (φ x) (f x)) :=
  integrable_pair_loc (dotCLM ℝ) hφ hc (fun _ _ => hf.continuousAt)

lemma pair_sub (hc : HasCompactSupport φ) (hφ : Continuous φ)
    (hf : Continuous f) (hg : Continuous g) :
    pair φ (f - g) = pair φ f - pair φ g := by
  simp [pair, dot_sub_right, integral_sub (integrable_dot hc hφ hf) (integrable_dot hc hφ hg)]

lemma pair_smul (φ : V d → V d) (c : ℝ) (f) : pair φ (c • f) = c * pair φ f := by
  simp [pair, dot_smul_right, integral_const_mul]

variable (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)

include hc hφ

lemma pair_grad (hp : ContDiff ℝ 1 p) :
    pair φ (grad p) = -∫ x, coordDivergence φ x * p x := by
  rw [integral_coordDivergence_mul (hφ.of_le (by simp)) hc
    (fun _ _ => hp.contDiffAt), neg_neg]
  rfl

lemma pair_coordLaplacian (hf : ContDiff ℝ ∞ f) :
    pair φ (coordLaplacian f) = pair (coordLaplacian φ) f :=
  (integral_pair_coordLaplacian (dotCLM ℝ) (hφ.of_le (by decide)) hc
    fun _ _ => (hf.of_le (by decide)).contDiffAt).symm

omit hc hφ in
lemma pair_grad_zero (hc : HasCompactSupport p) (hp : ContDiff ℝ ∞ p)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ x, coordDivergence f x = 0) :
    pair (grad p) f = 0 := by
  rw [pair, integral_grad_dot (hp.of_le (by simp)) hc
    (fun _ _ => (hf.of_le (by simp)).contDiffAt)]
  simp [hs]

end

end Energy

section

open Energy

variable {φ v u : V d → V d}

theorem integral_dot_coordLaplacian (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hv : ContDiff ℝ 2 v) :
    ∫ x, dot (φ x) (coordLaplacian v x) = - ∑ i, ∫ x, dot (partialDeriv i φ x) (partialDeriv i v x) :=
  integral_pair_coordLaplacian_right (dotCLM ℝ) hφ hc (fun _ _ => hv.contDiffAt)

theorem integral_dot_matrixDivergence_outer (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) :
    ∫ x, dot (φ x) (matrixDivergence (fun y => outer (v y) (u y)) x) =
      -∫ x, dot (advect u φ x) (v x) := by
  have h : ContDiff ℝ 1 (fun y => outer (v y) (u y)) := contDiff_bil_apply (hf := hv) (outerCLM ℝ) hu
  have r := matrixDivergence_op.ibp (dotCLM ℝ) hφ hc (fun _ _ => h.contDiffAt)
  symm
  rw [neg_eq_iff_eq_neg]
  simp only [← dotCLM_apply]
  rw [← r]
  simp only [advect, map_sum, sum_apply, matDivCoeff_apply, outer_apply, dot_unitVec_right,
    dotCLM_apply, dot_smul_left, dot_smul_right]

theorem integral_dot_advect (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 u) (hs : ∀ x, coordDivergence u x = 0) :
    ∫ x, dot (φ x) (advect u v x) = -∫ x, dot (advect u φ x) (v x) := by
  have h := integral_dot_matrixDivergence_outer hφ hc hv hu
  simp_rw [fun x => matrixDivergence_outer_zero (hv.differentiable one_ne_zero x)
    (hu.differentiable one_ne_zero x) (hs x)] at h
  exact h

lemma Energy.pair_advect (hc : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hs : ∀ x, coordDivergence u x = 0) :
    pair φ (advect u v) = -pair (advect u φ) v :=
  integral_dot_advect (hφ.of_le (by simp)) hc (hv.of_le (by simp)) (hu.of_le (by simp)) hs

end

namespace Energy

/-! ## Localizing the energy

Diffusion: `D` is the dissipative term, `visc` the localization error.
See `pair_test_coordLaplacian`. The advective term costs a flux, via
`pair_test_advect`.
-/

def test (χ : V d → ℝ) (w : V d → V d) : V d → V d := χ • (χ • w)

def D (χ : V d → ℝ) (w : V d → V d) :=
  ∑ i : Fin d, ∫ x, ‖partialDeriv i (χ • w) x‖ ^ 2

def visc (χ : V d → ℝ) (w : V d → V d) :=
  ∑ i : Fin d, ∫ x, partialDeriv i χ x ^ 2 * ‖w x‖ ^ 2

def flux (χ : V d → ℝ) (u w : V d → V d) :=
  ∫ x, χ x * advect u χ x * ‖w x‖ ^ 2

def press (χ : V d → ℝ) (w : V d → V d) (p : V d → ℝ) :=
  ∫ x, coordDivergence (test χ w) x * p x

variable {χ : V d → ℝ} {w : V d → V d} (hc : HasCompactSupport χ ∨ HasCompactSupport w)
  (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w)

/-- Viscous localization error costs kinetic energy times slope squared. -/
lemma visc_le {E K : ℝ} (energy : (∫ x, ‖w x‖ ^ 2) ≤ E)
    (hi : Integrable (fun x => ‖w x‖ ^ 2)) (bd : ∀ x, ‖fderiv ℝ χ x‖ ≤ K) :
    visc χ w ≤ (d : ℝ) * (K ^ 2 * E) := by
  rw [show (d : ℝ) * (K ^ 2 * E) = ∑ _i : Fin d, K ^ 2 * E by simp]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left energy (sq_nonneg K))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hi.const_mul _) (.of_forall fun x => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_partialDeriv_le i).trans (bd x)) _

section
include hc

lemma loc_compact : HasCompactSupport (χ • w) :=
  hc.elim (·.smul_right) (·.smul_left)

lemma test_compact : HasCompactSupport (test χ w) := (loc_compact hc).smul_left

end

private lemma right {f g : V d → ℝ}
    (hc : HasCompactSupport f ∨ HasCompactSupport w) :
    HasCompactSupport (fun x => (f x * g x) * ‖w x‖ ^ 2) := by
  change HasCompactSupport (f * g * (fun x => ‖w x‖ ^ 2))
  exact hc.elim (·.mul_right.mul_right)
    (fun h => (h.norm.comp_left (g := (· ^ 2)) (by simp)).mul_left)

section

include hχ hw

lemma test_smooth : ContDiff ℝ ∞ (test χ w) :=
  hχ.smul (hχ.smul hw)

include hc

lemma int_visc (i : Fin d) : Integrable (fun x => partialDeriv i χ x ^ 2 * ‖w x‖ ^ 2) := by
  refine Continuous.integrable_of_hasCompactSupport
    (((contDiff_partialDeriv hχ (m := ∞) i
      (by simp)).continuous.pow 2).mul (hw.continuous.norm.pow 2))
    ?_
  change HasCompactSupport (fun x => partialDeriv i χ x ^ 2 * ‖w x‖ ^ 2)
  simp only [pow_two (partialDeriv i χ _)]
  exact right (hc.imp_left (hasCompactSupport_partialDeriv · i))

/-- Diffusion: square completion, leaving a cutoff error with no
derivatives on the velocity. -/
private lemma completion (i : Fin d) :
    -(∫ x, dot (partialDeriv i (test χ w) x) (partialDeriv i w x)) =
      (∫ x, partialDeriv i χ x ^ 2 * ‖w x‖ ^ 2) - ∫ x, ‖partialDeriv i (χ • w) x‖ ^ 2 := by
  have ip := integrable_norm_sq
    ((contDiff_partialDeriv (hχ.smul hw) (m := ∞) i
      (by simp)).continuous) (hasCompactSupport_partialDeriv (loc_compact hc) i)
  rw [← integral_sub (int_visc hc hχ hw i) ip, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have dχ := hχ.differentiable (by simp) x
  have dw := hw.differentiable (by simp) x
  dsimp only
  change -dot (partialDeriv i (fun x => χ x • (χ x • w x)) x) _ =
    _ - ‖partialDeriv i (fun x => χ x • w x) x‖ ^ 2
  rw [partialDeriv_smul i dχ (dχ.fun_smul dw), partialDeriv_smul i dχ dw]
  simp only [← dot_self, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
    dot_comm (w x) (partialDeriv i w x)]
  ring

lemma pair_test_coordLaplacian : pair (test χ w) (coordLaplacian w) = visc χ w - D χ w := by
  rw [pair, integral_dot_coordLaplacian ((test_smooth hχ hw).of_le (by simp)) (test_compact hc)
    (hw.of_le (by decide)), visc, D, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => completion hc hχ hw i

variable {u : V d → V d} (hu : ContDiff ℝ ∞ u)

include hu

lemma int_flux : Integrable (fun x => χ x * advect u χ x * ‖w x‖ ^ 2) :=
  ((hχ.continuous.mul (contDiff_advect hu hχ (by simp)).continuous).mul
    (hw.continuous.norm.pow 2)).integrable_of_hasCompactSupport (right hc)

lemma pair_test_advect (hs : ∀ x, coordDivergence u x = 0) :
    pair (test χ w) (advect u w) = -flux χ u w := by
  have hf := hχ.smul hw
  have hz : pair (χ • w) (advect u (χ • w)) = 0 := by
    have h := pair_advect (loc_compact hc) hf hu hf hs
    rw [pair_comm (advect _ _)] at h
    exact eq_zero_of_neg_eq h.symm
  apply eq_neg_of_add_eq_zero_left
  rw [pair, flux, ← integral_add
    (integrable_dot (test_compact hc) (test_smooth hχ hw).continuous
      (contDiff_advect hu hw (by simp)).continuous)
    (int_flux hc hχ hw hu)]
  refine Eq.trans ?_ hz
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  change dot (χ x • χ x • w x) _ + _ =
    dot (χ x • w x) (advect u (fun x => χ x • w x) x)
  rw [advect_smul u (hχ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
  simp only [dot_smul_left, dot_smul_right, dot_add_right, dot_self]
  ring

end

lemma coordDivergence_test {x : V d} (sχ : DifferentiableAt ℝ χ x)
    (sw : DifferentiableAt ℝ w x) (hs : coordDivergence w x = 0) :
    coordDivergence (test χ w) x = 2 * χ x * advect w χ x := by
  change coordDivergence (fun x => χ x • χ x • w x) x = _
  rw [coordDivergence_smul sχ (sχ.fun_smul sw), advect_smul_left, coordDivergence_smul sχ sw, hs]
  ring

end Energy

/-! ## Comparison to the operator norm -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_fderiv_sq_le (v : V d → E) (x : V d) :
    ‖fderiv ℝ v x‖ ^ 2 ≤ ∑ i, ‖partialDeriv i v x‖ ^ 2 :=
  norm_clm_sq_le _

lemma integral_norm_fderiv_sq_le {v : V d → E}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤ ∑ i, ∫ x, ‖partialDeriv i v x‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, Integrable (fun x => ‖partialDeriv i v x‖ ^ 2) :=
    fun i _ => integrable_norm_sq (contDiff_partialDeriv hv (m := 0) i
      (by simp)).continuous (hasCompactSupport_partialDeriv hc i)
  rw [← integral_finsetSum _ h]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_finsetSum _ h)
    (.of_forall <| norm_fderiv_sq_le v)

namespace Gagliardo

/-! ## Sobolev and interpolation -/

theorem norm_power_l2 {v : R3 → R3} (hv : Continuous v) (hc : HasCompactSupport v)
    {n : ℕ} (hn : n ≠ 0) :
    MemLp (fun x => ‖v x‖ ^ n) 2 volume :=
  (hv.norm.pow _).memLp_of_hasCompactSupport (hc.norm.comp_left (g := (· ^ n)) (zero_pow hn))

def Dirichlet (v : R3 → R3) := ∑ i, ∫ x, ‖partialDeriv i v x‖ ^ 2

theorem dirichlet_nonneg (v : R3 → R3) : 0 ≤ Dirichlet v := by
  unfold Dirichlet
  positivity

/-- Compact test case of the homogeneous Sobolev inequality, via Mathlib. -/
theorem embedding : ∃ C > 0, ∀ {v : R3 → R3}, ContDiff ℝ 1 v → HasCompactSupport v →
    (eLpNorm v 6 volume).toReal ≤ C * Real.sqrt (Dirichlet v) := by
  let C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R3) 2
  refine ⟨(C : ℝ) + 1, by positivity, fun {v} hv hc => ?_⟩
  have dim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have h : eLpNorm v 6 volume ≤ C * eLpNorm (fderiv ℝ v) 2 volume := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using
      eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hv hc (p := 2) (p' := 6)
        (by norm_num) (by rw [dim]; decide) (by rw [dim]; norm_num)
  have hd : MemLp (fderiv ℝ v) 2 volume :=
    (hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hd.eLpNorm_lt_top.ne) h).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  refine mul_le_mul (by simp) ?_ ENNReal.toReal_nonneg (by positivity)
  apply Real.le_sqrt_of_sq_le
  refine (eLpNorm_toReal_pow 2 (by decide) hd).trans_le ?_
  exact integral_norm_fderiv_sq_le hv hc

theorem interpolate {v : R3 → R3} (hv : Continuous v) (hc : HasCompactSupport v) :
    (∫ x, ‖v x‖ ^ 4) ^ 2 ≤ (∫ x, ‖v x‖ ^ 2) * ∫ x, ‖v x‖ ^ 6 := by
  have key := integral_mul_le_sqrt_mul_sqrt
    (hv.memLp_of_hasCompactSupport hc).norm (norm_power_l2 hv hc (n := 3) (by decide))
  simp_rw [← pow_succ', ← pow_mul] at key
  apply (pow_le_pow_left₀ (by positivity) key 2).trans
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem compact_GN :
    ∃ C > 0, ∀ {f : R3 → R3}, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, ‖f x‖ ^ 4) ^ 2 ≤
        C * (∫ x, ‖f x‖ ^ 2) * (∑ i, ∫ x, ‖partialDeriv i f x‖ ^ 2) ^ 3 := by
  obtain ⟨C, Cpos, emb⟩ := embedding
  refine ⟨C ^ 6, pow_pos Cpos _, fun {v} hv hc => (interpolate hv.continuous hc).trans ?_⟩
  have hv6 : MemLp v 6 volume := hv.continuous.memLp_of_hasCompactSupport hc
  have h := pow_le_pow_left₀ ENNReal.toReal_nonneg (emb (hv.of_le (by simp)) hc) 6
  rw [mul_pow, show 6 = 2 * 3 from rfl, pow_mul (Real.sqrt _),
    Real.sq_sqrt (dirichlet_nonneg _)] at h
  rw [mul_comm (C ^ 6), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((eLpNorm_toReal_pow 6 (by decide) hv6).symm.trans_le h)
    (by positivity)

end Gagliardo

/-! ## Pointwise identities -/

theorem lap_square {Q : E →L[ℝ] E →L[ℝ] ℝ} (hsym : ∀ a b, Q a b = Q b a)
    {f : V d → E} (hf : ContDiff ℝ 2 f) (x : V d) :
    coordLaplacian (fun y => Q (f y) (f y)) x =
      2 * (Q (f x) (coordLaplacian f x) + ∑ i, Q (partialDeriv i f x) (partialDeriv i f x)) := by
  have df := hf.differentiable (by norm_num)
  unfold coordLaplacian
  rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : partialDeriv i (fun y => Q (f y) (f y)) =
      (fun y => (2 : ℝ) • Q (f y) (partialDeriv i f y)) := by
    ext y
    rw [partialDeriv_bil _ _ (df y) (df y), smul_eq_mul, two_mul, hsym]
  have di := (contDiff_partialDeriv hf i (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [hp, partialDeriv_const_smul, partialDeriv_bil _ _ (df x) (di x), add_comm, smul_eq_mul]

theorem pd_sq_eq_curl_sq_add (u : R3 → R3) (x : R3) :
    ∑ i, ‖partialDeriv i u x‖ ^ 2 =
      ‖curl u x‖ ^ 2 + ∑ i, ∑ j, partialDeriv i u x j * partialDeriv j u x i := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, curl]
  ring

end VectorCalculus

end

end OAI.Analysis
