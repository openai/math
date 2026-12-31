module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingLie
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# An initial witness

Near the north pole we use Minkowski modulated by the exponential
of the product of spatial coordinates divided by radius cubed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Frost

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Coord Cyl _root_.Set Metric _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

def u (x : V 4) := x 1 * x 2 * x 3 / rad x ^ 3
def a := 1 / √(1 + frostRadius ^ 2)
def p : V 4 := tx 1 0

variable {x : V 4}

lemma p_val (i : Fin 4) : p i = if i = 0 then 1 else 0 := by
  cases i using Fin.cases <;> simp [p]

lemma pne : p ≠ 0 := fun h => by simpa [p_val] using congrFun h 0
lemma plat : lat p = 1 := by simp [lat, rad, dotProduct, p_val]

lemma rpos : 0 < frostRadius := by unfold frostRadius; positivity

lemma apos : 0 < a := by unfold a; positivity
lemma alt : a < 1 := by
  apply (div_lt_one (by positivity)).mpr
  rw [Real.lt_sqrt zero_le_one]
  simpa using sq_pos_of_pos rpos

lemma cd_u (hx : x ≠ 0) : ContDiffAt ℝ ∞ u x := by
  refine .div ?_ ((contDiffAt_rad hx).pow 3) (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')
  fun_prop

lemma frost_sm (hx : x ≠ 0) : ContDiffAt ℝ ∞ frost x :=
  (((Real.smoothTransition.contDiff.contDiffAt.comp x
    ((((contDiffAt_lat hx).sub contDiffAt_const).mul contDiffAt_const).div_const _)).mul
      (cd_u hx))).exp

lemma frost_eq (hx : frostRadius * x 0 ≤ rad (sp x)) : frost x = 1 := by
  suffices hh : lat x ≤ a by
    unfold frost
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul, Real.exp_zero]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hh) (by norm_num)) (sub_pos.mpr alt).le
  rcases le_or_gt (x 0) 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg h (rad_nonneg _)).trans apos.le
  have hr : 0 < rad x := rad_pos_iff.mpr fun e => by simp [e] at h
  apply (div_le_div_iff₀ hr (by positivity)).mpr
  rw [one_mul]
  apply le_of_sq_le_sq _ hr.le
  rw [mul_pow, Real.sq_sqrt (by positivity),
    show rad x ^ 2 = x 0 ^ 2 + rad (sp x) ^ 2 by
      rw [rad_sq, rad_sq, dotProduct, Fin.sum_univ_succ, sq]; rfl,
    mul_add, mul_one, mul_comm _ (frostRadius ^ 2), ← mul_pow]
  exact add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg rpos.le h.le) hx _)

lemma frost_smul {t : ℝ} (ht : 0 < t) (x : V 4) : frost (t • x) = frost x := by
  simp only [frost, lat_smul ht, rad_smul, abs_of_pos ht, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [show (t * x 1) * (t * x 2) * (t * x 3) = t ^ 3 * (x 1 * x 2 * x 3) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')]

lemma germ : frost =ᶠ[𝓝 p] fun x => Real.exp (u x) := by
  have h : (1 + a) / 2 < lat p := by rw [plat]; linarith [alt]
  filter_upwards [(contDiffAt_lat (k := 1) pne).continuousAt.eventually (le_mem_nhds h)] with x hx
  unfold frost
  dsimp only
  rw [Real.smoothTransition.one_of_one_le, one_mul]
  · rfl
  · apply (le_div_iff₀ (sub_pos.mpr alt)).mpr
    change _ ≤ (lat x - a) * 2
    linarith

/-! The factor in the Minkowski conformal Killing equation is
minus the modulation derivative; it vanishes along coordinate axes.
Its Hessian vanishes by the Ricci identity, so the factor vanishes too.
This leaves a Minkowski Killing field annihilating the modulation,
which we rule out directly. -/

lemma du (hx : x ≠ 0) (v : V 4) :
    u x * (3 * rad x ^ 2 * (dir x ⬝ᵥ v)) + rad x ^ 3 * fderiv ℝ u x v =
      (x 1 * x 2) * v 3 + x 3 * (x 1 * v 2 + x 2 * v 1) := by
  have h : (fun x => u x * rad x ^ 3) =ᶠ[𝓝 x] fun x => x 1 * x 2 * x 3 :=
    (eventually_ne_nhds hx).mono fun _ he => div_mul_cancel₀ _ (pow_ne_zero _ (rad_pos_iff.mpr he).ne')
  have hp (i : Fin 4) : DifferentiableAt ℝ (fun z => z i) x := by fun_prop
  have hd (i : Fin 4) : fderiv ℝ (fun z => z i) x v = v i := by
    exact DFunLike.congr_fun ((ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ).fderiv (x := x)) v
  have hr := differentiableAt_rad hx
  have he := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_mul ((cd_u hx).differentiableAt (by simp)) (hr.fun_pow 3),
    fderiv_fun_pow _ hr, fderiv_fun_mul ((hp 1).fun_mul (hp 2)) (hp 3),
    fderiv_fun_mul (hp 1) (hp 2)] at he
  simpa [mul_add, hd, fderiv_rad hx] using he

def factor (X : V 4 → V 4) (x : V 4) := -fderiv ℝ u x (X x)

lemma axis (X : V 4 → V 4) (i : Fin 4) (t : ℝ) (he : x = p + t • Pi.single i 1) (hx : x ≠ 0) :
    factor X x = 0 := by
  suffices hw : u x = 0 ∧ x 1 * x 2 * X x 3 + x 3 * (x 1 * X x 2 + x 2 * X x 1) = 0 by
    have h := (du hx (X x)).trans hw.2
    rw [hw.1, zero_mul, zero_add] at h
    exact neg_eq_zero.mpr ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (rad_pos_iff.mpr hx).ne'))
  conv => lhs; unfold u
  generalize X x = v
  subst x
  fin_cases i <;> simp [p_val]

lemma const {f : V 4 → ℝ} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball p r)
    (hf : ∀ x ∈ ball p r, ContDiffAt ℝ 1 f x)
    (hd : ∀ x ∈ ball p r, ∀ i, pd i f x = 0) : f x = f p := by
  refine isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun x hx => ((hf x hx).differentiableAt one_ne_zero).differentiableWithinAt)
    ?_ hx (mem_ball_self hr)
  intro z hz
  ext v
  rw [fderiv_apply_eq_sum_pd]
  simp [hd z hz]

lemma eta_metric {n : ℕ∞ω} : IsMetricAt n (fun _ => eta 4) x :=
  ⟨contDiffAt_const, .of_forall fun _ => Matrix.isSymm_diagonal _, by
    simp only [eta, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => by split <;> simp⟩

structure Test (X : V 4 → V 4) (r : ℝ) : Prop where
  hr : 0 < r
  ne : ∀ x ∈ ball p r, x ≠ 0
  cd : ∀ x ∈ ball p r, ContDiffAt ℝ 4 X x
  lie : ∀ x ∈ ball p r, lieDeriv X (fun _ => eta 4) x = factor X x • eta 4

variable [CurvatureAPI] [ConformalAPI] {X : V 4 → V 4} {r : ℝ}

lemma Test.factor_zero (h : Test X r) (hx : x ∈ ball p r) : factor X x = 0 := by
  have hp := mem_ball_self (x := p) h.hr
  have hf y (hy : y ∈ ball p r) : ContDiffAt ℝ 2 (factor X) y :=
    (((cd_u (h.ne y hy)).fderiv_right (by decide)).clm_apply
      ((h.cd y hy).of_le (by decide))).neg
  refine (const h.hr hx (fun y hy => (hf y hy).of_le (by decide)) ?_).trans
    (axis X 0 0 (by simp) pne)
  intro y hy i
  refine (const h.hr hy (fun z hz => (hf z hz).pd i (by decide)) ?_).trans ?_
  · intro z hz j
    have e := CK.hess_zero eta_metric (by rw [ricci_const]) (hf z hz) (h.cd z hz)
      ((isOpen_ball.eventually_mem hz).mono (h.lie ·))
    simpa [hessian, christ_const] using Matrix.ext_iff.mpr e j i
  · have ht : HasDerivAt (fun t : ℝ => p + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1)).const_add p
    refine (((hf p hp).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 ht (by simp)).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq ?_)
    exact (ht.continuousAt.eventually (eventually_ne_nhds (by simpa using pne))).mono
      fun t he => axis X i t rfl he

lemma Test.diag (h : Test X r) (hx : x ∈ ball p r) (i : Fin 4) :
    pd i X x i = 0 := by
  have he := h.lie x hx
  rw [h.factor_zero hx, zero_smul] at he
  have h0 := Matrix.ext_iff.mpr he i i
  simp [lieDeriv, eta, jacmat] at h0
  split at h0 <;> linarith

lemma Test.spatial (h : Test X r) (hx : x ∈ ball p r) (hn : ∀ i, x i ≠ 0) {i : Fin 4}
    (hi : i ≠ 0) : X x i = 0 := by
  -- Move to the hyperplane, using the diagonal equation.
  let b (t : ℝ) : V 4 := fun j => if j = i then t else x j
  have bx : b (x i) = x := by ext j; by_cases j = i <;> simp [*, b]
  have hx' := (dist_pi_lt_iff h.hr).mp hx
  have hip : p i = 0 := by simp [p_val, hi]
  have hb t (ht : t ∈ ball 0 r) : b t ∈ ball p r := by
    refine (dist_pi_lt_iff h.hr).mpr fun j => ?_
    by_cases hj : j = i
    · subst j; simpa [b, hip] using ht
    · simpa [b, hj] using hx' j
  have hd t (ht : t ∈ ball 0 r) : HasDerivAt (fun t => X (b t) i) 0 t := by
    rw [← h.diag (hb _ ht) i]
    refine hasDerivAt_pi.mp (((h.cd _ (hb _ ht)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      t (f := b) (hasDerivAt_pi.mpr fun j => ?_)) i
    by_cases hj : j = i
    · subst j; simpa [b] using hasDerivAt_id' t
    · simpa [b, hj] using hasDerivAt_const t (x j)
  have h0 := mem_ball_self (x := (0 : ℝ)) h.hr
  rw [← bx]
  refine (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv) (by simpa [hip] using hx' i) h0).trans ?_
  -- Use vanishing of the modulation derivative.
  have hy := hb _ h0
  have de := du (h.ne _ hy) (X (b 0))
  rw [neg_eq_zero.mp (h.factor_zero hy), mul_zero, add_zero] at de
  unfold u at de
  generalize X (b 0) = v at *
  fin_cases i
  · contradiction
  all_goals have he := de.symm; simp [b, hn] at he; exact he

lemma Test.vanish (h : Test X r) (hx : x ∈ ball p r) (hn : ∀ i, x i ≠ 0) : X x = 0 := by
  ext i
  by_cases hi : i ≠ 0
  · exact h.spatial hx hn hi
  push Not at hi; subst i
  have hr : rad x ≠ 0 := (rad_pos_iff.mpr (h.ne _ hx)).ne'
  have de := du (h.ne _ hx) (X x)
  rw [neg_eq_zero.mp (h.factor_zero hx), mul_zero, add_zero] at de
  simp [u, dotProduct, dir, Fin.sum_univ_succ, h.spatial hx hn, hn, hr] at de
  exact de

lemma Test.zero (h : Test X r) (hx : x ∈ ball p r) : X x = 0 := by
  -- Extend across coordinate hyperplanes.
  let f (t : ℝ) : V 4 := fun i => if x i = 0 then t else x i
  have hf : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases he : x i = 0
    · simpa [f, he] using (show Tendsto (fun t => t) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    · simp [f, he]
  apply tendsto_nhds_unique ((h.cd _ hx).continuousAt.tendsto.comp hf)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, hf.eventually (isOpen_ball.eventually_mem hx)] with t ht hx
  exact (h.vanish hx fun i => by by_cases he : x i = 0 <;> simp [f, he, show t ≠ 0 from ne_of_gt ht]).symm

def model (C : ℝ) (x : V 4) := (C * Real.exp (u x)) • eta 4

variable {C : ℝ}

omit [CurvatureAPI] [ConformalAPI] in
lemma metric (hC : 0 < C) (hx : x ≠ 0) : IsMetricAt 4 (model C) x := by
  refine ⟨(contDiffAt_const.mul ((cd_u hx).exp.of_le (by decide))).smul contDiffAt_const,
    .of_forall fun y => (Matrix.isSymm_diagonal _).smul _, ?_⟩
  rw [model, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_pos hC (Real.exp_pos _)).ne')
    (eta_metric (n := 4) (x := x)).det_ne

omit [CurvatureAPI] [ConformalAPI] in
lemma lie_flat (hC : 0 < C) (hx : x ≠ 0) (h : lieDeriv X (model C) x = 0) :
    lieDeriv X (fun _ => eta 4) x = factor X x • eta 4 := by
  apply smul_right_injective _ (mul_pos hC (Real.exp_pos (u x))).ne'
  have hd := (((cd_u hx).differentiableAt (by decide)).hasFDerivAt.exp.const_mul C).smul_const (eta 4)
  have he : fderiv ℝ (model C) x (X x) =
      (C * (Real.exp (u x) * fderiv ℝ u x (X x))) • eta 4 :=
    DFunLike.congr_fun hd.fderiv _
  rw [lieDeriv, he, model, add_eq_zero_iff_neg_eq] at h
  simpa [lieDeriv, factor, smul_add, smul_smul, mul_assoc] using h.symm

variable [KillingAPI]

lemma no_killing {g : V 4 → Mat 4 4} (hC : 0 < C) (hr : 0 < r)
    (hn : ∀ x ∈ ball p r, x ≠ 0) (he : EqOn g (model C) (ball p r)) :
    NoKilling g (ball p r) := by
  intro Y c hc hY h
  have hm x hx := metric hC (hn x hx)
  have hs : EqOn (symgrad (model C) Y) (c • model C) (ball p r) := by
    intro x hx
    rw [← Killing.symgrad_congr (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)) .rfl, h hx,
      Pi.smul_apply, Pi.smul_apply, he hx]
  let X x := (model C x)⁻¹ *ᵥ Y x
  have ht : Test X r := by
    refine ⟨hr, hn, fun x hx => ((hm x hx).contDiffAt.matrix_inv (hm x hx).det_ne).matrix_mulVec
      (KillingAPI.boot (n := 4) (hm x hx) (hY x hx)
        (hs.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))),
      fun x hx => lie_flat hC (hn x hx) ?_⟩
    exact (KillingAPI.symgrad_eq_lieDeriv ((hm x hx).of_le (by decide))
      ((hY x hx).differentiableAt (by decide))).symm.trans
        ((hs hx).trans (by rw [hc rfl, zero_smul]; rfl))
  intro x hx
  have hz := congrArg ((model C x) *ᵥ ·) (ht.zero hx)
  simpa [X, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm x hx).det_ne)] using hz

public theorem api : FrostAPI where
  pos _ := Real.exp_pos _
  eq_one := frost_eq
  smul := frost_smul
  smooth := frost_sm
  witness {α C g} hα hC h := by
    have ev : ∀ᶠ x in 𝓝 p, (x ≠ 0 ∧ α < lat x) ∧ met g x = model C x := by
      filter_upwards [eventually_ne_nhds pne,
        (contDiffAt_lat (k := 1) pne).continuousAt.eventually (lt_mem_nhds (plat.symm ▸ hα)),
        germ, h] with x hn ha he h
      exact ⟨⟨hn, ha⟩, by rw [h, he]; rfl⟩
    obtain ⟨r, hr, e⟩ := nhds_basis_closedBall.eventually_iff.mp ev
    exact ⟨p, r, hr, fun _ hx => (e hx).1, no_killing hC hr
      (fun _ hx => (e (ball_subset_closedBall hx)).1.1)
      (fun _ hx => (e (ball_subset_closedBall hx)).2)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Frost.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Frost
