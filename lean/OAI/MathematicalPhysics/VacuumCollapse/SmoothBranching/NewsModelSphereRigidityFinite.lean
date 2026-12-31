module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelSphereRigidity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Möbius rigidity for a C¹ sphere

For an isometric null immersion as in `sph.rigidity`, the angular map is
conformal. In stereographic charts it is locally holomorphic or
antiholomorphic. Thus this map, then also the time component (determined
up to sign by isometry), are actually smooth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions

open _root_.Filter Topology
open scoped _root_.Matrix _root_.ContDiff FastInstances FastInstances.Normed

private def complexOf (r : ℝ) (hr : r * r = 1) : V 2 ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun x := ⟨x 0, r * x 1⟩
    map_add' _ _ := Complex.ext rfl (mul_add ..)
    map_smul' t x := by apply Complex.ext <;> simp; ring
    invFun z := ![z.re, r * z.im]
    left_inv x := by
      ext i; fin_cases i
      · rfl
      · exact show r * (r * x 1) = x 1 by rw [← mul_assoc, hr, one_mul]
    right_inv z := Complex.ext rfl (show r * (r * _) = _ by rw [← mul_assoc, hr, one_mul])
  }

private def ea : V 2 := ![1, 0]
private def eb : V 2 := ![0, 1]

private lemma dot_ea : ea ⬝ᵥ ea = 1 := by simp [ea, dotProduct, Fin.sum_univ_two]

private lemma algebra_cr {u v : V 2} {D N r : ℝ}
    (d : D = u 0 * v 1 - u 1 * v 0) (n : N = u ⬝ᵥ u) (ny : N ≠ 0)
    (ort : u ⬝ᵥ v = 0) (hr : r * r = 1) (sy : D * D = N * N)
    (ne : N + r * D ≠ 0) :
    complexOf r hr v = Complex.I * complexOf r hr u := by
  have e : D = r * N := by
    apply mul_left_cancel₀ ne
    linear_combination r * sy - N * D * hr
  subst D; subst N
  simp only [dotProduct, Fin.sum_univ_two] at ny ort e
  apply Complex.ext
  · rw [Complex.I_mul_re]
    change v 0 = -(r * u 1)
    apply mul_left_cancel₀ ny
    linear_combination u 0 * ort - u 1 * e
  · rw [Complex.I_mul_im]
    have vy : v 1 = r * u 0 := by
      apply mul_left_cancel₀ ny
      linear_combination u 1 * ort + u 0 * e
    change r * v 1 = u 0
    rw [vy, ← mul_assoc, hr, one_mul]

/-- Equal-length orthogonal vectors give Cauchy-Riemann, with choice of
orientation constant locally. -/
private theorem exists_cr {x : V 2} {u v : V 2 → V 2}
    (cu : ContinuousAt u x) (cv : ContinuousAt v x)
    (h : ∀ᶠ y in 𝓝 x, u y ⬝ᵥ u y ≠ 0 ∧ v y ⬝ᵥ v y = u y ⬝ᵥ u y ∧ u y ⬝ᵥ v y = 0) :
    ∃ L : V 2 ≃L[ℝ] ℂ, ∀ᶠ y in 𝓝 x, L (v y) = Complex.I * L (u y) := by
  let D y := u y 0 * v y 1 - u y 1 * v y 0
  let N y := u y ⬝ᵥ u y
  have cD : ContinuousAt D x := by
    obtain hu := continuousAt_pi.mp cu
    obtain hv := continuousAt_pi.mp cv
    exact ((hu _).mul (hv _)).sub ((hu _).mul (hv _))
  have cN : ContinuousAt N x := cu.dotProduct cu
  have sq : ∀ᶠ y in 𝓝 x, D y * D y = N y * N y := by
    filter_upwards [h] with y hy
    rcases hy with ⟨-, hy, ort⟩
    calc
      _ = N y * (v y ⬝ᵥ v y) - (u y ⬝ᵥ v y) ^ 2 := by
        simp only [D, N, dotProduct, Fin.sum_univ_two]; ring
      _ = _ := by rw [ort, hy]; ring
  have nx : N x ≠ 0 := h.self_of_nhds.1
  let r := D x / N x
  have hr : r * r = 1 := by rw [div_mul_div_comm, sq.self_of_nhds, div_self (mul_ne_zero nx nx)]
  have diff : N x + r * D x ≠ 0 := by
    rw [div_mul_eq_mul_div, sq.self_of_nhds, mul_div_cancel_right₀ _ nx, ← two_mul]
    exact mul_ne_zero two_ne_zero nx
  refine ⟨complexOf r hr, ?_⟩
  filter_upwards [h, sq, (cN.add (continuousAt_const.mul cD)).eventually_ne diff]
    with y hy sy ne
  exact algebra_cr (N := N y) (D := D y) rfl rfl hy.1 hy.2.2 hr sy ne

private lemma conformal_smooth {g : V 2 → V 2} {x} (c : ContDiffAt ℝ 1 g x)
    (h : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, a ≠ 0 ∧ ∀ v w,
      fderiv ℝ g y v ⬝ᵥ fderiv ℝ g y w = a * (v ⬝ᵥ w)) :
    ContDiffAt ℝ ∞ g x := by
  have ct (v) : ContinuousAt (fun y => fderiv ℝ g y v) x :=
    (c.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  obtain ⟨L, cr⟩ := exists_cr (ct ea) (ct eb) (by
    filter_upwards [h] with y hy
    obtain ⟨a, ha, i⟩ := hy
    rw [i, i, i]
    simpa [ea, eb, dotProduct, Fin.sum_univ_two] using ha)
  let K := complexOf 1 (one_mul _)
  have e₁ : K.symm 1 = ea := by
    change (![1, 1 * 0] : V 2) = _
    rw [mul_zero]; rfl
  have e₂ : K.symm Complex.I = eb := by
    change (![0, 1 * 1] : V 2) = _
    rw [mul_one]; rfl
  have hol : AnalyticAt ℂ (L ∘ g ∘ K.symm) (K x) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have k : Tendsto K.symm (𝓝 (K x)) (𝓝 x) :=
      by simpa using K.symm.continuous.tendsto (K x)
    filter_upwards [k.eventually cr, k.eventually (c.eventually (by decide))] with z hz cz
    have dz := cz.differentiableAt one_ne_zero
    have hd := L.hasFDerivAt.comp z (dz.hasFDerivAt.comp z K.symm.hasFDerivAt)
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    change L (fderiv ℝ g _ (K.symm Complex.I)) = Complex.I * L (fderiv ℝ g _ (K.symm 1))
    rw [e₁, e₂]; exact hz
  have ok : ContDiffAt ℝ ∞ (L.symm ∘ (L ∘ g ∘ K.symm) ∘ K) x :=
    L.symm.contDiff.contDiffAt.comp _ ((hol.contDiffAt.restrict_scalars ℝ).comp _
      K.contDiff.contDiffAt)
  apply ok.congr_of_eventuallyEq
  filter_upwards with y; simp

private lemma param_tan (b : Bool) (y v : V 2) :
    param b y ⬝ᵥ fderiv ℝ (param b) y v = 0 := by
  rw [← frame_jac_stereo_symm, ← Matrix.mulVec_mulVec]
  exact dot_frame ((stereo b).symm y) _

private lemma metric {b : Bool} {F : V 2 → V 4} {g : V 2 → V 2} {x}
    (df : DifferentiableAt ℝ F x) (dg : DifferentiableAt ℝ g x)
    (eq : ∀ᶠ y in 𝓝 x, sp (F y) = F y 0 • param b (g y)) (v w) :
    bil (eta 4) (fderiv ℝ F x v) (fderiv ℝ F x w) =
      F x 0 ^ 2 * (factor (g x) ^ 2 * (fderiv ℝ g x v ⬝ᵥ fderiv ℝ g x w)) := by
  let t y := F y 0
  have dt : DifferentiableAt ℝ t x := differentiableAt_pi.mp df _
  have dp := (contDiff_param b 1).differentiable one_ne_zero (g x)
  have e : spCLM 3 ∘ F =ᶠ[𝓝 x] t • (param b ∘ g) := eq
  have de := e.fderiv_eq (𝕜 := ℝ)
  rw [((spCLM 3).hasFDerivAt.comp x df.hasFDerivAt).fderiv,
    fderiv_smul dt (dp.comp _ dg), fderiv_comp _ dp dg, fderiv_apply df] at de
  have d (a) : sp (fderiv ℝ F x a) =
      F x 0 • fderiv ℝ (param b) (g x) (fderiv ℝ g x a) +
      fderiv ℝ F x a 0 • param b (g x) :=
    DFunLike.congr_fun de a
  rw [bil_eta, d, d]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dot_fderiv_param, param_unit, param_tan,
    dotProduct_comm (fderiv ℝ (param b) (g x) _) (param b (g x))]
  ring

private lemma smooth_square {t : V 2 → ℝ} {x} (c : ContinuousAt t x)
    (ne : t x ≠ 0) (sq : ContDiffAt ℝ ∞ (fun y => t y ^ 2) x) :
    ContDiffAt ℝ ∞ t x := by
  have sqt := sq.sqrt (pow_ne_zero _ ne)
  rcases lt_or_gt_of_ne ne with hx | hx
  · apply sqt.neg.congr_of_eventuallyEq
    filter_upwards [c.eventually (gt_mem_nhds hx)] with y hy
    change t y = -√(t y ^ 2)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]
  · apply sqt.congr_of_eventuallyEq
    filter_upwards [c.eventually (lt_mem_nhds hx)] with y hy using (Real.sqrt_sq hy.le).symm

/-- Smoothness in one stereographic chart on the domain. `g` is the angular
output in a second stereographic chart; its conformality follows via
`metric` (Minkowski inner product restricted to the null cone). -/
private lemma smooth {F : V 2 → V 4} (c : ∀ x, ContDiffAt ℝ 1 F x)
    (ne : ∀ x, F x ≠ 0)
    (null : ∀ x, bil (eta 4) (F x) (F x) = 0)
    (iso : ∀ x v w, bil (eta 4) (fderiv ℝ F x v) (fderiv ℝ F x w) =
      factor x ^ 2 * (v ⬝ᵥ w))
    (x) : ContDiffAt ℝ ∞ F x := by
  let θ y := (F y 0)⁻¹ • sp (F y)
  have t (y) : F y 0 ≠ 0 := NP.Alt.Sphere.time_ne (null y).le (ne y)
  have unit (y) : θ y ⬝ᵥ θ y = 1 := by
    have e : sp (F y) ⬝ᵥ sp (F y) = F y 0 * F y 0 := by
      have := null y
      rwa [bil_eta, neg_add_eq_sub, sub_eq_zero] at this
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, e,
      inv_mul_cancel_left₀ (t y), inv_mul_cancel₀ (t y)]
  have ct := contDiffAt_pi.mp (c x) 0
  have cθ : ContDiffAt ℝ 1 θ x := (ct.inv (t x)).smul (c x).sp

  let b := side (n := 2) ⟨θ x, unit x⟩
  have bx : denom b (θ x) ≠ 0 := (zero_lt_one.trans_le (denom_side _)).ne'
  let g := proj b ∘ θ
  have cg : ContDiffAt ℝ 1 g x := (contDiffAt_proj b _ bx).comp x cθ
  have eq : ∀ᶠ y in 𝓝 x, sp (F y) = F y 0 • param b (g y) := by
    filter_upwards [((contDiff_denom b 1).contDiffAt.comp x cθ).continuousAt.eventually_ne bx]
      with y hy
    unfold g
    rw [Function.comp_apply, param_proj _ (unit y) hy]
    exact (smul_inv_smul₀ (t y) _).symm
  let ν y := factor (g y) ^ 2
  have nz (y : V 2) := pow_ne_zero 2 (factor_pos y).ne'
  have i : ∀ᶠ y in 𝓝 x, ∀ v w, F y 0 ^ 2 * (ν y * (fderiv ℝ g y v ⬝ᵥ fderiv ℝ g y w)) =
      factor y ^ 2 * (v ⬝ᵥ w) := by
    filter_upwards [cg.eventually (by decide), eq.eventually_nhds] with y gy ey v w
    exact (metric ((c y).differentiableAt one_ne_zero) (gy.differentiableAt one_ne_zero)
      ey v w).symm.trans (iso ..)

  have cg' : ContDiffAt ℝ ∞ g x := by
    apply conformal_smooth cg
    filter_upwards [i] with y iy
    have hn : F y 0 ^ 2 * ν y ≠ 0 := mul_ne_zero (pow_ne_zero _ (t y)) (nz _)
    refine ⟨_, div_ne_zero (nz y) hn, fun v w => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm, mul_assoc, iy]
  let D y := ν y * (fderiv ℝ g y ea ⬝ᵥ fderiv ℝ g y ea)
  have tD : ∀ᶠ y in 𝓝 x, F y 0 ^ 2 * D y = factor y ^ 2 := by
    filter_upwards [i] with y iy
    unfold D; rw [iy, dot_ea, mul_one]
  have dn : ∀ᶠ y in 𝓝 x, D y ≠ 0 := by
    filter_upwards [tD] with y e
    exact (mul_ne_zero_iff.mp (e.symm ▸ nz y)).2
  have cD : ContDiffAt ℝ ∞ D x := by
    have d : ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y ea) x :=
      (cg'.fderiv_right (by decide)).clm_apply contDiffAt_const
    exact (((contDiff_factor _).contDiffAt.comp _ cg').pow _).mul (d.dotProduct d)
  have ct' : ContDiffAt ℝ ∞ (fun y => F y 0) x := by
    apply smooth_square ct.continuousAt (t x)
    apply (((contDiff_factor _).contDiffAt.pow 2).div cD dn.self_of_nhds).congr_of_eventuallyEq
    filter_upwards [tD, dn] with y e h using (eq_div_iff h).mpr e

  apply (ct'.tx (ct'.smul ((contDiff_param b _).contDiffAt.comp x cg'))).congr_of_eventuallyEq
  filter_upwards [eq] with y ey
  change F y = tx (F y 0) (F y 0 • param b (g y))
  simp [← ey]

/-- `rigidity` for C¹ isometric null immersions. -/
public theorem rigidity_one {U : V 3 → V 4} (cd : ∀ n, rad n = 1 → ContDiffAt ℝ 1 U n)
    (ne : ∀ n, rad n = 1 → U n ≠ 0)
    (null : ∀ n, rad n = 1 → bil (eta 4) (U n) (U n) = 0)
    (iso : ∀ n, rad n = 1 → ∀ a b, n ⬝ᵥ a = 0 → n ⬝ᵥ b = 0 →
      bil (eta 4) (fderiv ℝ U n a) (fderiv ℝ U n b) = a ⬝ᵥ b) :
    ∃ A, pull (eta 4) A = eta 4 ∧ ∀ n, rad n = 1 → U n = A *ᵥ tx 1 n := by
  have cp (b : Bool) : ∀ x : V 2, ContDiffAt ℝ ∞ (U ∘ param b) x := by
    have u (x : V 2) : rad (param b x) = 1 := rad_eq_one.mpr (param_unit b x)
    refine smooth (fun x => (cd _ (u x)).comp x (contDiff_param _ _).contDiffAt)
      (fun x => ne _ (u x)) (fun x => null _ (u x)) ?_
    intro x v w
    rw [fderiv_comp x ((cd _ (u x)).differentiableAt one_ne_zero)
      ((contDiff_param b 1).differentiable one_ne_zero x)]
    exact (iso _ (u x) _ _ (param_tan b x v) (param_tan b x w)).trans (dot_fderiv_param ..)

  have nz {n : V 3} (h : rad n = 1) : n ≠ 0 := by rintro rfl; simp at h
  have c (n : V 3) (h : rad n = 1) : ContDiffAt ℝ ∞ (U ∘ dir) n := by
    let b := side (n := 2) ⟨n, rad_eq_one.mp h⟩
    have hn : denom b (dir n) ≠ 0 := by
      rw [dir_eq h]; exact (zero_lt_one.trans_le (denom_side _)).ne'
    have t : ContDiffAt ℝ ∞ dir n := contDiffAt_dir (nz h)
    apply ((cp b _).comp n ((contDiffAt_proj _ _ hn).comp n t)).congr_of_eventuallyEq
    have d := ((contDiff_denom b _).contDiffAt.comp n t).continuousAt
    filter_upwards [d.eventually_ne hn, continuousAt_id.eventually_ne (nz h)] with m hm nm
    exact congrArg U (param_proj b (rad_eq_one.mp (rad_dir nm)) hm).symm
  have fd {n : V 3} (h : rad n = 1) {a} (ha : n ⬝ᵥ a = 0) :
      fderiv ℝ (U ∘ dir) n a = fderiv ℝ U n a := by
    rw [fderiv_comp n ((cd _ (rad_dir (nz h))).differentiableAt one_ne_zero)
      (differentiableAt_dir (nz h)), ContinuousLinearMap.comp_apply, fderiv_dir (nz h),
      h, dir_eq h, ha, zero_smul, sub_zero, inv_one, one_smul]
  obtain ⟨A, hA, e⟩ := rigidity c (fun n h => ne _ (rad_dir (nz h)))
    (fun n h => null _ (rad_dir (nz h))) (by
      intro n h a b ha hb
      rw [fd h ha, fd h hb]; exact iso n h a b ha hb)
  refine ⟨A, hA, fun n h => ?_⟩
  simpa [dir_eq h] using e n h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph
