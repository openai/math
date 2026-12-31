module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Ambient angular derivatives

Round projector shorthand; angular derivative calculus; tangent divergence theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

namespace NP.Alt
open scoped SmoothAt TangentTactic TensorRing.Gen

open Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open News

local notation "I" => Fin 3

variable {n : V 3} {k : ℕ∞ω}

lemma proj_def (n : V 3) (i j) :
    proj n i j = (if i = j then 1 else 0) - n i * n j := by
  simp [proj, q, Matrix.one_apply, Matrix.vecMulVec]

lemma proj_symm (n : V 3) (i j) : proj n i j = proj n j i := by
  simp only [proj_def]
  tensor_ring

lemma cd_proj (n : V 3) : ContDiffAt ℝ k proj n := by
  unfold proj q Matrix.vecMulVec
  smooth_at

lemma proj_tan (hn : n ∈ sky) (i) : ∑ j, n j * proj n j i = 0 := by
  have h : ∑ j, n j * n j = 1 := rad_eq_one.mp hn
  simp only [proj_def]
  tensor_ring [h]

lemma proj_mul (hn : n ∈ sky) (i j) :
    ∑ l, proj n i l * proj n l j = proj n i j := by
  have h : ∑ i, n i * n i = 1 := rad_eq_one.mp hn
  simp only [proj_def]
  tensor_ring [h]

lemma proj_trace (hn : n ∈ sky) : ∑ i, proj n i i = 2 := by
  have h : ∑ i, n i * n i = 1 := rad_eq_one.mp hn
  simp only [proj_def, ↓reduceIte]
  tensor_ring [h]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : V 3 → F}

lemma cd_da3 (i) (hf : ContDiffAt ℝ (k + 1) f n) : ContDiffAt ℝ k (da3 i f) n := by
  have hp := cd_proj (k := k) n
  unfold da3 Matrix.col
  smooth_at

lemma da3_tangent (f : V 3 → F) (hn : n ∈ sky) :
    ∑ i, n i • da3 i f n = 0 := by
  have p : ∑ i, n i • (proj n).col i = 0 := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      proj_symm n j, smul_eq_mul, Pi.zero_apply] using proj_tan hn j
  simp only [da3, ← map_smul, ← map_sum, p, map_zero]

lemma da3_congr (hn : n ∈ sky) (h : f =ᶠ[𝓝[sky] n] g)
    (hf : DifferentiableAt ℝ f n) (hg : DifferentiableAt ℝ g n) (i) :
    da3 i f n = da3 i g n := by
  change rad n = 1 at hn
  have ne : n ≠ 0 := rad_pos_iff.mp (by rw [hn]; norm_num)
  have hd := (contDiffAt_dir ne).differentiableAt one_ne_zero
  have hdir : Tendsto dir (𝓝 n) (𝓝[sky] n) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [ContinuousAt, dir_eq hn] using hd.continuousAt)
      ((eventually_ne_nhds ne).mono fun _ hy => rad_dir hy)
  have d := (h.comp_tendsto hdir).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rwa [dir_eq hn]) hd, fderiv_comp _ (by rwa [dir_eq hn]) hd,
    dir_eq hn] at d
  have dz : n ⬝ᵥ (proj n).col i = 0 := proj_tan hn i
  simpa only [ContinuousLinearMap.comp_apply, fderiv_dir ne, hn, dir_eq hn,
    dz, zero_smul, sub_zero, inv_one, one_smul, da3]
    using DFunLike.congr_fun d ((proj n).col i)

/-- On a cylinder slice, this is `da`. -/
lemma da3_cyl (t : ℝ) {f : V 4 → F} (hf : DifferentiableAt ℝ f (tx t n)) (i) :
    da3 i (fun m => f (tx t m)) n = da i f (tx t n) := by
  unfold da3 da ea proj q
  tangent_deriv
  · simp only [sp_tx]; rfl
  · exact hf

lemma da3_proj (n) (i j k) :
    da3 i proj n j k = -(proj n j i * n k + n j * proj n k i) := by
  unfold da3
  have : proj = fun n => Matrix.of fun j k => (if j = k then 1 else 0) - n j * n k := by
    ext; exact proj_def ..
  nth_rw 1 [this]
  tangent_deriv
  simp

lemma da3_pair (hf : ContDiffAt ℝ 2 f n) (i j) :
    da3 i (da3 j f) n + n j • da3 i f n =
      fderiv ℝ (fderiv ℝ f) n ((proj n).col i) ((proj n).col j) -
      proj n j i • fderiv ℝ f n n := by
  have P : (da3 i proj n).col j = - (n j • (proj n).col i + proj n j i • n) := by
    funext l
    simp only [Matrix.col_apply, da3_proj, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold da3 Matrix.col at *
  tangent_deriv
  · rw [P, map_neg, map_add, map_smul, map_smul]
    abel
  · exact (hf.fderiv_right (by decide)).differentiableAt one_ne_zero
  · exact (cd_proj _).differentiableAt one_ne_zero

lemma da3_comm (hf : ContDiffAt ℝ 2 f n) (i j) :
    da3 i (da3 j f) n + n j • da3 i f n =
    da3 j (da3 i f) n + n i • da3 j f n := by
  rw [da3_pair hf, da3_pair hf, proj_symm n j i]
  congr 1
  exact hf.isSymmSndFDerivAt (by simp) _ _

lemma cd_divQ {B} (h : ContDiffAt ℝ (k + 1) B n) : ContDiffAt ℝ k (divQ B) n := by
  unfold divQ
  smooth_at
  exact cd_da3 _ h

lemma cd_dd {B} (h : ContDiffAt ℝ (k + 2) B n) : ContDiffAt ℝ k (dd B) n := by
  unfold dd
  smooth_at
  exact cd_da3 _ (cd_divQ (by rwa [add_assoc]))

lemma cd_curlQ {X} (h : ContDiffAt ℝ (k + 1) X n) : ContDiffAt ℝ k (curlQ X) n := by
  unfold curlQ
  smooth_at
  all_goals first | exact cd_da3 _ h | simp

/-- Compute with two extensions on the sky. -/
lemma da3_congr_tan (hn : n ∈ sky) (h : EqOn f g sky) (i)
    {u v : F} (hf : HasTan n ((proj n).col i) f u)
    (hg : HasTan n ((proj n).col i) g v) : u = v := by
  rw [← hf.eq, ← hg.eq]
  exact da3_congr hn (eventually_mem_nhdsWithin.mono h) hf.diff hg.diff i

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.TT.div_tangent {B} (h : Plane.TT k B) (hk : 1 ≤ k)
    (hn : n ∈ sky) : n ⬝ᵥ divQ B n = 0 := by
  have D := ((h.cd n hn).of_le hk).differentiableAt one_ne_zero
  have bt (i) : (∑ j, B n i j * n j) = 0 := congrFun (h.tangent _ hn) i
  have tr : ∑ i, B n i i = 0 := h.trace _ hn
  have eq (i) : (∑ j, da3 i B n i j * n j) + B n i i = 0 := by
    apply da3_congr_tan hn (f := fun n => ∑ j, B n i j * n j)
      (g := fun _ => 0) (fun m hm => congrFun (h.tangent m hm) i) i
    · tangent_deriv (disch := assumption)
      simp only [Matrix.col_apply, proj_def, da3]
      tensor_ring! [bt]
    · exact HasTan.const ..
  simp only [dotProduct, divQ]
  tensor_ring! [fun i => eq_neg_of_add_eq_zero_left (eq i), tr]

/-- Integration by parts for one angular derivative. -/
lemma integral_da3 {f : V 3 → ℝ} (h : ∀ n ∈ sky, ContDiffAt ℝ 1 f n) (i) :
    ∫ n, da3 i f n - 2 * n i * f n ∂roundArea 3 = 0 := by
  let e (i : I) : V 3 := Pi.single i 1
  let A (j : I) : V 3 →ₗ[ℝ] V 3 :=
    (LinearMap.proj j).smulRight (e i) - (LinearMap.proj i).smulRight (e j)
  have skew (j) (n) : n ⬝ᵥ A j n = 0 := by
    change _ ⬝ᵥ (n j • e i - n i • e j) = _
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [e, dotProduct_single_one, smul_eq_mul]
    ring
  have eq (j) (n) :
      A j n = n j • (proj n).col i - n i • (proj n).col j := by
    change n j • e i - n i • e j = _
    funext l
    simp only [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.col_apply, proj_def]
    ring
  let F (j : I) n := f n * n j
  have cd (j n) (hn : n ∈ sky) : ContDiffAt ℝ 1 (F j) n := by
    have := h n hn
    unfold F
    smooth_at
  let H j n := fderiv ℝ (F j) n (A j n)
  have z (j) : ∫ n, H j n ∂roundArea 3 = 0 := Round.integral_skew _ (skew j) (cd j)
  have hi (j) : Integrable (H j) (roundArea 3) := Round.integrable fun n hn =>
    (((cd j n hn).continuousAt_fderiv one_ne_zero).clm_apply
      (A j).continuous_of_finiteDimensional.continuousAt).continuousWithinAt
  trans ∫ n, ∑ j, H j n ∂roundArea 3
  · apply integral_congr_ae
    filter_upwards [Round.ae_unit] with n hn
    have D (j k) : da3 k (F j) n = da3 k f n * n j + f n * proj n j k := by
      unfold da3 F
      tangent_deriv
      · rfl
      · exact (h n hn).differentiableAt one_ne_zero
    have Dh (j) : H j n = n j * da3 i (F j) n - n i * da3 j (F j) n := by
      unfold H; rw [eq, map_sub, map_smul, map_smul]; rfl
    have un : ∑ i, n i * n i = 1 := rad_eq_one.mp hn
    have tn : ∑ i, n i * da3 i f n = 0 := da3_tangent _ hn
    simp only [Dh, D]
    tensor_ring [un, tn, proj_tan hn, proj_trace hn]
  · rw [integral_finsetSum _ (fun j _ => hi j)]
    simp only [z, Finset.sum_const_zero]

lemma integral_div {X : V 3 → V 3} (h : ∀ n ∈ sky, ContDiffAt ℝ 1 X n)
    (ht : ∀ n ∈ sky, n ⬝ᵥ X n = 0) :
    ∫ n, ∑ i, da3 i X n i ∂roundArea 3 = 0 := by
  let f i n := X n i
  have cd (i n) (hn : n ∈ sky) : ContDiffAt ℝ 1 (f i) n := by
    have := h n hn
    unfold f
    smooth_at
  trans ∫ n, ∑ i, (da3 i (f i) n - 2 * n i * f i n) ∂roundArea 3
  · apply integral_congr_ae
    filter_upwards [Round.ae_unit] with n hn
    have D (i) : da3 i (f i) n = da3 i X n i := by
      unfold da3 f
      tangent_deriv
      · rfl
      · exact (h n hn).differentiableAt one_ne_zero
    have tn : ∑ i, n i * f i n = 0 := ht _ hn
    simp only [D]
    tensor_ring [tn]
  · rw [integral_finsetSum]
    · simp_rw [fun i => integral_da3 (cd i) i, Finset.sum_const_zero]
    · exact fun i _ => Round.integrable fun n hn =>
        ((cd_da3 (k := 0) i (cd i n hn)).continuousAt.sub
          ((continuousAt_const.mul (continuous_apply i).continuousAt).mul
            (cd i n hn).continuousAt)).continuousWithinAt

end NP.Alt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
