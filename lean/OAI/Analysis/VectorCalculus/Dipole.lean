module

public import OAI.Analysis.VectorCalculus.IntegrationByParts
public import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.VectorCalculus.Adjugate
import OAI.Analysis.VectorCalculus.Volume

/-!
# First moment of compactly supported vorticity

It identifies with (cross product by) the dipole. In particular
if we have a compact impulse, only its mean matters for this moment.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open _root_.MeasureTheory
open scoped FastVector FastNormed

variable {𝕜 : Type} [RCLike 𝕜]

def dipole (f : R3 → V 3 𝕜) : V 3 𝕜 :=
  (2 : 𝕜)⁻¹ • ∫ x, cross (ofRealVec 𝕜 x) (f x)

/-! ## Means -/

section

variable {d : ℕ} {f : V d → V d 𝕜}

theorem ext_dot {x y : V d 𝕜} (h : ∀ a, dot a x = dot a y) : x = y := by
  ext i
  simpa using h (unitVec i)

private theorem dot_integral_left (a : V d 𝕜) (hf : Integrable f) :
    dot a (∫ x, f x) = ∫ x, dot (f x) a := by
  rw [dot_comm]
  exact ((dotCLM 𝕜).flip a).integral_comp_comm hf |>.symm

theorem grad_dot_position (a : V d 𝕜) (x) :
    grad (fun y => dot a (ofRealVec 𝕜 y)) x = a := by
  ext i
  rw [grad_apply, partialDeriv_dot _ (by fun_prop) (by fun_prop)]
  simp [partialDeriv]

theorem integral_eq_zero_of_coordDivergence (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hd : coordDivergence f = 0) :
    ∫ x, f x = 0 := by
  refine ext_dot fun a => ?_
  rw [dot_integral_left _ (hf.continuous.integrable_of_hasCompactSupport hc)]
  simpa [hd, grad_dot_position] using
    (integral_coordDivergence_mul (g := fun x => dot a (ofRealVec 𝕜 x)) hf hc
      (fun _ _ => contDiffAt_dot contDiffAt_const (by fun_prop))).symm

end

/-! ## Dipoles -/

variable {f g : R3 → V 3 𝕜}

theorem integrable_dipole (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable fun x => cross (ofRealVec 𝕜 x) (f x) := by
  simpa only [ContinuousLinearMap.flip_apply, crossCLM_apply] using
    integrable_pair_loc (g := ofRealVec 𝕜) (crossCLM 𝕜).flip hf hc (by fun_prop)

theorem dot_dipole (hf : Continuous f) (hc : HasCompactSupport f) (a) :
    dot a (dipole f) =
      (2 : 𝕜)⁻¹ * ∫ x, dot (f x) (cross a (ofRealVec 𝕜 x)) := by
  rw [dipole, dot_smul_right, dot_integral_left _ (integrable_dipole hf hc)]
  simp only [← dot_cross _ _ (ofRealVec 𝕜 _), dot_comm]

theorem dipole_curl (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    dipole (curl f) = ∫ x, f x := by
  refine ext_dot fun a => ?_
  rw [dot_dipole (contDiff_curl hf (k := 0)
    (by simp)).continuous (hasCompactSupport_diffOp (hf := hc) curl_op),
    integral_curl_dot hf hc (fun _ _ => contDiffAt_cross contDiffAt_const (by fun_prop)),
    dot_integral_left _ (hf.continuous.integrable_of_hasCompactSupport hc)]
  simp only [curl_position, dot_smul_right, integral_const_mul, inv_mul_cancel_left₀ (by
    norm_num : (2 : 𝕜) ≠ 0)]

/-- The first moment as tested against a direction `a`. To compute also against `b`,
we add the pairing with a gradient (zero by the divergence condition) so it
becomes a triple product, extracting the dipole. -/
theorem first_moment (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hd : coordDivergence f = 0) (a) :
    (∫ x, dot a (ofRealVec 𝕜 x) • f x) = cross (dipole f) a := by
  let l (v : V 3 𝕜) := fun x => dot v (ofRealVec 𝕜 x)
  have ls v : ContDiff ℝ 1 (l v) := contDiff_dot contDiff_const (by fun_prop)
  refine ext_dot fun b => ?_
  have int : Integrable (fun x => dot a (ofRealVec 𝕜 x) • f x) :=
    ((ls a).smul hf).continuous.integrable_of_hasCompactSupport (hc.smul_left (f := l a))
  rw [dot_integral_left _ int, dot_cross, dot_comm (dipole f), dot_dipole hf.continuous hc]
  let φ := fun x => l a x * l b x
  have s : ContDiff ℝ 1 φ := (ls _).mul (ls _)
  have e : ∫ x, dot (f x) (grad φ x) = 0 := by
    simpa [hd] using (integral_coordDivergence_mul hf hc (fun _ _ => s.contDiffAt)).symm
  have hi {v : R3 → V 3 𝕜} (hv : Continuous v) : Integrable fun x => dot (f x) (v x) := by
    simp only [← dotCLM_apply]
    exact integrable_pair_loc (dotCLM 𝕜) hf.continuous hc (fun _ _ => hv.continuousAt)
  conv_rhs => rw [← add_zero (∫ _, _), ← e]
  rw [← integral_add]
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [φ]
    rw [grad_mul ((ls _).differentiable_one _)
      ((ls _).differentiable_one _), cross_cross_left]
    simp only [l, grad_dot_position, dot_smul_left, dot_add_right, dot_sub_right, dot_smul_right]
    ring
  · exact hi (by simp only [← crossCLM_apply]; fun_prop)
  · exact hi (contDiff_grad s (k := 0) (by simp)).continuous

/-! ## Transformations -/

theorem dipole_smul (c : 𝕜) (f : R3 → V 3 𝕜) :
    dipole (c • f) = c • dipole f := by
  simp only [dipole, Pi.smul_apply, cross_smul_right, integral_smul]
  exact smul_comm ..

theorem dipole_add (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) :
    dipole (f + g) = dipole f + dipole g := by
  simp only [dipole, Pi.add_apply, cross_add_right]
  rw [integral_add (integrable_dipole hf hc) (integrable_dipole hg hd), smul_add]

theorem dipole_sub (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) :
    dipole (f - g) = dipole f - dipole g := by
  simp only [dipole, Pi.sub_apply, cross_sub_right]
  rw [integral_sub (integrable_dipole hf hc) (integrable_dipole hg hd), smul_sub]

theorem dipole_translate (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hd : coordDivergence f = 0) (z : R3) :
    dipole (fun x => f (x - z)) = dipole f := by
  simp only [dipole]
  rw [← integral_add_right_eq_self (fun x => cross (ofRealVec 𝕜 x) (f (x - z))) z]
  simp only [map_add, add_sub_cancel_right, cross_add_left]
  have h := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  let L := crossCLM 𝕜 (ofRealVec 𝕜 z)
  change (2 : 𝕜)⁻¹ • (∫ x, cross (ofRealVec 𝕜 x) (f x) + L (f x)) = _
  rw [integral_add (integrable_dipole hf.continuous hc) (L.integrable_comp h),
    L.integral_comp_comm h, integral_eq_zero_of_coordDivergence hf hc hd, map_zero, add_zero]

theorem dipole_dilate (f : R3 → V 3 𝕜) {r : ℝ} (hr : 0 < r) :
    dipole (fun x => f (r⁻¹ • x)) = r ^ 4 • dipole f := by
  let h (x) := cross (ofRealVec 𝕜 x) (f x)
  have he (x) : cross (ofRealVec 𝕜 x) (f (r⁻¹ • x)) = r • h (r⁻¹ • x) := by
    let L := (crossCLM 𝕜).flip (f (r⁻¹ • x))
    change L (ofRealVec 𝕜 x) = r • L (ofRealVec 𝕜 (r⁻¹ • x))
    rw [map_smul, L.map_smul_of_tower, smul_inv_smul₀ hr.ne']
  simp only [dipole, he]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg _ h hr.le,
    smul_smul, show Module.finrank ℝ R3 = 3 by simp, ← pow_succ']
  exact smul_comm ..

open Metric

theorem norm_dipole_le {r B : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, ‖f x‖ ≤ B) (hs : ∀ x, r < ‖x‖ → f x = 0) :
    ‖dipole f‖ ≤ 10 * r ^ 4 * B := by
  have hB := (norm_nonneg _).trans (hb 0)
  rw [dipole, norm_smul, norm_inv, RCLike.norm_ofNat,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 r)]
  · calc
      _ ≤ 2⁻¹ * (r * B * (r ^ 3 * 6)) := by
        refine mul_le_mul_of_nonneg_left (norm_integral_closedBall_le hr fun x hx => ?_)
          (by positivity)
        refine (norm_cross_le ..).trans ?_
        rw [norm_ofRealVec]
        exact mul_le_mul (mem_closedBall_zero_iff.mp hx) (hb x) (norm_nonneg _) hr
      _ = 3 * r ^ 4 * B := by ring
      _ ≤ _ := by gcongr; norm_num
  · intro x hx
    rw [hs x (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h)))]
    simp

theorem cof_isometry (O : R3 ≃ₗᵢ[ℝ] R3) (hd : (O : Mat 3 3).det = 1) :
    cof (ofRealMat 𝕜 (O : Mat 3 3)) = ofRealMat 𝕜 (O : Mat 3 3) := by
  have ha : transp (O : Mat 3 3) = adjug (O : Mat 3 3) :=
    left_inv_eq_right_inv (transp_mul_of_isometry O.norm_map)
      (by rw [mul_adjug, hd, one_smul])
  rw [cof, ← ofRealMat_adjug, ← ha, ofRealMat_transp, transp_transp]

theorem dipole_rotate (hf : Continuous f) (hc : HasCompactSupport f)
    (O : R3 ≃ₗᵢ[ℝ] R3) (hd : (O : Mat 3 3).det = 1) :
    dipole (fun x => ofRealMat 𝕜 (O : Mat 3 3) (f (O.symm x))) =
      ofRealMat 𝕜 (O : Mat 3 3) (dipole f) := by
  let A := (O : Mat 3 3)
  let B := ofRealMat 𝕜 A
  have hb : cof B = B := cof_isometry O hd
  rw [dipole, dipole, map_smul]
  rw [← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding,
    ← B.integral_comp_comm (integrable_dipole hf hc)]
  refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
  simp only [O.symm_apply_apply]
  change cross (ofRealVec 𝕜 (A x)) (B _) = B _
  rw [← ofRealMat_ofRealVec]
  change cross (B _) (B _) = B _
  rw [← cof_cross, hb]

end VectorCalculus

end

end OAI.Analysis
