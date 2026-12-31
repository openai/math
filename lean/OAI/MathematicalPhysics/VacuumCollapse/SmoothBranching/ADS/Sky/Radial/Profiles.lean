module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Radial.Virial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Radial tests in model limits

Cf. ADS `zphoton`; see `Virial` for the inequalities.
At small radii we work with the first-order profile of the
physical metric, scaling derivatives with local radius. The
candidate profiles are Schwarzschild and flat.

On macroscopic scales we expect the compact metric and
its Schouten tensor to be near those of the empty model.
An identity from Einstein allows one to test convexity of
inverse conformal factor in terms of compact data only,
crucial near the wall.

We work with arbitrary internal test points.
If the scaled radius is in `[2.91,3.04]`, we don't have
to verify any inequality there. Otherwise:

* At tiny radius, the scaled jet tends to a Profile.
* Macroscopically, compact Schouten tends to empty Schouten,
  including for points extremely near the wall.

Thus we can transport the strict model inequalities.
This verification establishes GuardAPI (using StableAPI).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Radial

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open Zone Real _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped FastInstances FastInstances.Elementwise

/-! ## Screen geometry -/

@[expose] public section

def ξ (n : V 3) (v : V 4) : ℝ := τ v + drift n v

lemma screen_nonneg {n : V 3} (hu : n ⬝ᵥ n = 1) (v : V 4) :
    0 ≤ screen n v v := by
  have h := abs_dotProduct_le n (sp v)
  rw [rad_eq_one.mpr hu, one_mul] at h
  rw [screen, drift, ← rad_sq, ← sq, sub_nonneg]
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

lemma screen_comm (n : V 3) (v w : V 4) :
    screen n v w = screen n w v := by
  rw [screen, screen, dotProduct_comm, mul_comm]

lemma τ_vertical : τ vertical = -1 := rfl

lemma drift_vertical (n : V 3) : drift n vertical = 0 := by
  simp [drift, vertical]

lemma screen_vertical (n : V 3) (v : V 4) : screen n vertical v = 0 := by
  simp [screen, drift_vertical]
  simp [vertical]

lemma τ_radial (n : V 3) : τ (radial n) = 0 := neg_zero

lemma drift_radial {n : V 3} (hu : n ⬝ᵥ n = 1) : drift n (radial n) = 1 := by
  simpa [radial, drift]

lemma screen_radial {n : V 3} (hu : n ⬝ᵥ n = 1) (v : V 4) :
    screen n (radial n) v = 0 := by
  simp [screen, radial, drift, hu]

lemma τ_pos {G : Mat 4 4} (hg : Sliced G) {v : V 4} (hn : ‖v‖ = 1)
    (ht : 0 ≤ τ v) (hv : bil G v v ≤ 0) : 0 < τ v :=
  ht.lt_of_ne (by
    intro he
    have hz := hg.spacelikeTime v hv (neg_eq_zero.mp he.symm)
    simp [hz] at hn)

/-! ## First jets

`push` recovers the geodesic acceleration when fed the metric
and its derivatives; `work` is the forcing in the energy identity.
`Profile` takes derivatives scaled by radius. In that structure,
`ρ` is model mass divided by radius, `n` unit radial,
`ξ` the null covector defining the Kerr-Schild update.
-/

abbrev Grad := V 4 →L[ℝ] Mat 4 4

def gamma (G : Mat 4 4) (D : Grad) : T3 4 :=
  fun i j k => 2⁻¹ * ∑ l, G⁻¹ i l *
    (D (Pi.single j 1) k l + D (Pi.single k 1) j l - D (Pi.single l 1) j k)

def push (G : Mat 4 4) (D : Grad) (v : V 4) : V 4 :=
  fun i => -∑ j, ∑ k, gamma G D i j k * v j * v k

def work (D : Grad) (v : V 4) : ℝ :=
  bil (D vertical) v v / 2

lemma gamma_cd {G : Mat 4 4} (h : G.det ≠ 0) (D : Grad) :
    ContDiffAt ℝ ∞ (fun p : Mat 4 4 × Grad => gamma p.1 p.2) (G, D) := by
  have hi := contDiffAt_matrix_inv (k := ∞) h
  unfold gamma
  fun_prop

lemma gamma_smul (G : Mat 4 4) (D : Grad) (x : ℝ) (i j k : Fin 4) :
    gamma G (x • D) i j k = x * gamma G D i j k := by
  simp only [gamma, smul_apply, Matrix.smul_apply,
    smul_eq_mul, ← mul_add, ← mul_sub]
  rw [mul_left_comm x, Finset.mul_sum _ _ x]
  simp only [mul_left_comm x]

lemma push_smul (G : Mat 4 4) (D : Grad) (v : V 4) (x : ℝ) :
    push G (x • D) v = x • push G D v := by
  ext
  simp only [push, Pi.smul_apply, smul_eq_mul, gamma_smul, mul_assoc, mul_neg, ← Finset.mul_sum]

lemma push_eq (g : Rep) (p v : V 4) (x : ℝ) :
    push (g p) (x • fderiv ℝ g p) v = x • accel g p v :=
  push_smul _ _ _ _

lemma work_eq (g : Rep) (p v : V 4) (x : ℝ) :
    work (x • fderiv ℝ g p) v = x * forcing g p v := by
  rw [work, smul_apply, smul_bil, mul_div_assoc, forcing]

/-- Schwarzschild first jet scaled by coordinate radius. -/
structure Profile (n : V 3) (ρ : ℝ) (G : Mat 4 4) (D : Grad) : Prop where
  unit : n ⬝ᵥ n = 1
  sliced : Sliced G
  metric (v w : V 4) :
    bil G v w = -(τ v * τ w) + drift n v * drift n w +
      screen n v w + 2 * ρ * ξ n v * ξ n w
  work (v : V 4) : work D v = 0
  motion (v w : V 4) :
    bil G w (push G D v) = 2 * ρ * (drift n v * ξ n v - screen n v v) * ξ n w -
      ρ * drift n w * ξ n v ^ 2

end

public lemma flat_profile {n : V 3} (hu : n ⬝ᵥ n = 1) :
    Profile n 0 (eta 4) 0 := by
  refine ⟨hu, sliced_eta _, ?_, ?_, ?_⟩
  · intro v w
    rw [bil_eta, screen, τ, τ]
    ring
  · intro v
    simp [work, zero_bil]
  · intro v w
    have he := push_smul (eta 4) 0 v 0
    rw [zero_smul, zero_smul] at he
    simp [he, bil_zero_right]

lemma curve (p v : V 4) : ∃ X : ℝ → V 4, X 0 = p ∧ HasDerivAt X v 0 :=
  ⟨fun t => p + t • v, by simp, by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)⟩

lemma curve_bil {X : ℝ → V 4} {u : V 4} (hx : HasDerivAt X u 0) {g : Rep}
    (hg : DifferentiableAt ℝ g (X 0)) (v w : V 4) :
    HasDerivAt (fun t => bil (g (X t)) v w) (bil (fderiv ℝ g (X 0) u) v w) 0 := by
  simpa [bil_zero_right, bil_zero_left] using deriv_bil (hg.hasFDerivAt.comp_hasDerivAt 0 hx)
    (hasDerivAt_const _ v) (hasDerivAt_const _ w)

lemma curve_drift {X : ℝ → V 4} {u : V 4} (hx : HasDerivAt X u 0)
    (hp : 0 < χ (X 0)) (v : V 4) :
    HasDerivAt (fun t => drift (pole (X t)) v) (screen (pole (X 0)) u v / χ (X 0)) 0 := by
  have he : drift (pole (X 0)) 0 = 0 := by simp [drift]
  simpa only [he, add_zero] using deriv_drift hx (hasDerivAt_const _ v) hp

section
open Align
variable [EndAPI]

lemma schw_metric (p v w : V 4) :
    bil (schw p) v w =
      bil (eta 4) v w + 2 * (χ p)⁻¹ * ξ (pole p) v * ξ (pole p) w := by
  rw [EndAPI.bil_schw, bil_eta]
  simp only [χ, ξ, τ, drift, pole]
  ring

lemma schw_deriv {p : V 4} (hp : 0 < χ p) (u v w : V 4) :
    χ p * bil (fderiv ℝ schw p u) v w =
      let n := pole p
      2 * (χ p)⁻¹ * (screen n u v * ξ n w + screen n u w * ξ n v -
        drift n u * ξ n v * ξ n w) := by
  obtain ⟨X, rfl, hx⟩ := curve p u
  have hb := curve_bil hx ((EndAPI.smooth_schw hp).differentiableAt (by simp)) v w
  simp only [schw_metric] at hb
  have he (a : V 4) : HasDerivAt (fun t => ξ (pole (X t)) a)
      (screen (pole (X 0)) u a / χ (X 0)) 0 :=
    (curve_drift hx hp a).const_add _
  rw [hb.unique (((((deriv_χ hx hp).inv hp.ne').const_mul 2).mul (he v) |>.mul (he w)).const_add _)]
  simp only [Pi.mul_apply, Pi.inv_apply]
  field_simp
  ring

public lemma schw_profile [CurvatureAPI] {p : V 4} (hp : 0 < χ p) :
    Profile (pole p) (χ p)⁻¹ (schw p) (χ p • fderiv ℝ schw p) := by
  have hs := EndAPI.sliced_schw hp
  have hg : Coord.IsMetricAt 1 schw p :=
    ⟨(EndAPI.smooth_schw hp).of_le (by simp), by
      filter_upwards [continuous_χ.continuousAt.eventually (lt_mem_nhds hp)] with q hq
      exact (EndAPI.sliced_schw hq).isSymm, hs.det_ne⟩
  refine ⟨pole_unit hp, hs, ?_, ?_, ?_⟩
  · intro v w
    rw [schw_metric, bil_eta, τ, τ, screen]
    ring
  · intro v
    rw [work, smul_apply, smul_bil, schw_deriv hp]
    simp [screen_vertical, drift_vertical]
  · intro v w
    rw [push_eq, accel, bil_smul_right, bil_neg_right, hg.bil_christApply]
    have hv := schw_deriv hp v w v
    dsimp only at hv
    rw [screen_comm _ v w] at hv
    linear_combination -hv + schw_deriv hp w v v / 2

end

/-! ## Schwarzschild identities and strict inequalities

With `D` the scaled derivative, `screen + drift of push`
equals geodesic radial acceleration times radius. Thus
`concavity` is the signed radial acceleration formula;
`ξ_push` encodes redshift near the horizon.

`upper` and `lower` are the limit virial signs. As radius
tends to zero, `scaleAccel` limits to drift squared plus
scaled radial acceleration, giving the upper sign after
timelike correction. `inner_sign` verifies the more delicate
lower sign; after multiplying by the radius ratio `r` it
rewrites in terms of positive quantities: drift squared,
`ξ` squared, `μ`, and angular square.
-/

namespace Profile
variable {n : V 3} {ρ : ℝ} {G : Mat 4 4} {D : Grad} (h : Profile n ρ G D)
include h

lemma energy_eq (v : V 4) :
    bil G vertical v = τ v - 2 * ρ * ξ n v := by
  rw [h.metric, τ_vertical, drift_vertical, screen_vertical,
    show ξ n vertical = -1 by rw [ξ, τ_vertical, drift_vertical, add_zero]]
  ring

lemma radial_eq (v : V 4) :
    bil G (radial n) v = drift n v + 2 * ρ * ξ n v := by
  rw [h.metric, τ_radial, drift_radial h.unit, screen_radial h.unit,
    show ξ n (radial n) = 1 by rw [ξ, τ_radial, drift_radial h.unit, zero_add]]
  ring

lemma mass (v : V 4) :
    -bil G v v = (1 - 2 * ρ) * ξ n v ^ 2 - 2 * drift n v * ξ n v - screen n v v := by
  rw [h.metric]
  unfold ξ
  ring

public lemma ξ_push (v : V 4) :
    τ (push G D v) + drift n (push G D v) = -(ρ * ξ n v ^ 2) := by
  have hv := h.motion v vertical
  have hr := h.motion v (radial n)
  rw [h.energy_eq] at hv
  rw [h.radial_eq] at hr
  simp only [ξ, τ_vertical, τ_radial, drift_vertical, drift_radial h.unit] at *
  linear_combination hv + hr

public lemma concavity (v : V 4) :
    screen n v v + drift n (push G D v) = (1 - 3 * ρ) * screen n v v - ρ * -bil G v v := by
  have hr := h.motion v (radial n)
  have he : ξ n (push G D v) = _ := h.ξ_push v
  rw [h.radial_eq, drift_radial h.unit,
    show ξ n (radial n) = 1 by rw [ξ, τ_radial, drift_radial h.unit, zero_add], he] at hr
  rw [h.mass]
  linear_combination hr

lemma trapped (hr : 1 < 2 * ρ) {v : V 4}
    (ht : 0 < τ v) (hv : bil G v v ≤ 0) :
    drift n v < 0 := by
  by_contra! hno
  have he : 0 < ξ n v := add_pos_of_pos_of_nonneg ht hno
  have hb := mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sq_pos_of_pos he)
  linarith only [hb, mul_nonneg hno he.le, screen_nonneg h.unit v, h.mass v, hv]

lemma expansion_neg {v w : V 4} (hv : drift n v < 0) (hw : ‖w‖ = 1)
    (ht : w 0 = 0) (hd : drift n w = 0) :
    screen n w w * bil G v (radial n) + bil G v (push G D w) < 0 := by
  have he : ξ n w = 0 := by simp [ξ, τ, hd, ht]
  have hb := h.sliced.bil_pos ht (by rintro rfl; simp at hw)
  simp [h.metric, τ, ht, hd, he] at hb
  rw [bil_comm h.sliced.isSymm, h.radial_eq, h.motion, he]
  linear_combination mul_neg_of_pos_of_neg hb hv

public lemma energy_pos (hr : 0 ≤ ρ) (hρ : 2 * ρ < 1) {v : V 4}
    (ht : 0 < τ v) (hv : bil G v v ≤ 0) :
    0 < bil G vertical v := by
  rcases le_or_gt (ξ n v) 0 with hξ | hξ
  · rw [h.energy_eq]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hξ).trans_lt ht)
  rw [h.energy_eq, show τ v = ξ n v - drift n v by unfold ξ; ring]
  have hf := mul_pos (sub_pos.mpr hρ) (sq_pos_of_pos hξ)
  apply (mul_lt_mul_iff_left₀ hξ).mp
  linarith only [hf, hv, h.mass v, screen_nonneg h.unit v]

lemma energy_sq (v : V 4) :
    bil G vertical v ^ 2 = drift n v ^ 2 + (1 - 2 * ρ) * (screen n v v + -bil G v v) := by
  rw [h.mass, h.energy_eq]
  unfold ξ
  ring

lemma upper (hr : 0 ≤ ρ) (hρ : 3 * ρ < 1) {v : V 4}
    (ht : 0 < τ v) (hv : bil G v v ≤ 0) :
    0 < drift n v ^ 2 + (screen n v v + drift n (push G D v)) + 4 * -bil G v v := by
  have he := h.energy_pos hr (by linarith) ht hv
  have hk := screen_nonneg h.unit v
  have hf := sub_pos.mpr hρ
  have hμ := neg_nonneg.mpr hv
  calc
    0 < (1 - 3 * ρ) * bil G vertical v ^ 2 := by positivity
    _ ≤ _ := by
      rw [h.energy_sq, h.concavity]
      linear_combination
        3 * drift n v ^ 2 * hr + 2 * ρ * (1 - 3 * ρ) * (hk + hμ) + (3 + 2 * ρ) * hμ

end Profile

lemma inner_sign {r ρ u d k μ a b : ℝ} (hr : r ∈ Icc 1.9 2.91) (he : r * ρ = 1)
    (hu : 0 < u) (hk : 0 ≤ k) (hm : 0 ≤ μ)
    (hn : μ = (1 - 2 * ρ) * (u + d) ^ 2 - 2 * d * (u + d) - k)
    (ha : a = (1 - 3 * ρ) * k - ρ * μ)
    (hb : b + a = k - ρ * (u + d) ^ 2) :
    0 < r * d * (u + 2 * d) - (2.91 - r) * (b + 2 * a) - 100 * a := by
  obtain ⟨hl, hh⟩ := hr
  have hr : 0 < r := by linarith
  let L := 2.91 - r
  have he₁ : 0 < L + r ^ 2 / 2 - r := by unfold L; nlinarith only [sq_nonneg (r - 2)]
  have he₂ : 0 < 100 + L - r ^ 2 / 2 := by unfold L; nlinarith only [hh, hr]
  have he₃ : 0 < (100 + L) * (3 - r) - r ^ 2 / 2 - L * r := by
    unfold L
    nlinarith only [hh, sq_nonneg (r - 2.91)]
  have he₄ : 0 < r ^ 2 * d ^ 2 + (L + r ^ 2 / 2 - r) * (u + d) ^ 2 := by
    rcases eq_or_ne d 0 with h | h
    · rw [h, add_zero]
      positivity
    · positivity
  have ha' : r * a = (r - 3) * k - μ := by
    linear_combination r * ha - (3 * k + μ) * he
  have hb' : r * (b + a) = r * k - (u + d) ^ 2 := by
    linear_combination r * hb - (u + d) ^ 2 * he
  change 0 < _ - L * (b + 2 * a) - _
  apply (mul_lt_mul_iff_right₀ hr).mp
  have hpos := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg he₄ (mul_nonneg he₂.le hm)) (mul_nonneg he₃.le hk)
  linear_combination hpos + (100 + L) * ha' + L * hb' - (r ^ 2 / 2) * hn +
    r * (u + d)^2 * he

lemma Profile.lower {n : V 3} {r ρ : ℝ} {G : Mat 4 4} {D : Grad}
    (h : Profile n ρ G D) (hr : r ∈ Icc 1.9 2.91) (he : r * ρ = 1) {v : V 4}
    (ht : 0 < τ v) (hv : bil G v v ≤ 0) :
    let a := screen n v v + drift n (push G D v)
    0 < r * drift n v * (τ v + 2 * drift n v) -
      (2.91 - r) * (τ (push G D v) + 2 * a) - 100 * a := by
  apply inner_sign hr he ht (screen_nonneg h.unit v) (neg_nonneg.mpr hv)
    (h.mass v) (h.concavity v)
  change _ = _ - ρ * ξ n v ^ 2
  linarith only [h.ξ_push v]

/-! ## Compact Schouten and physical acceleration -/

open Coord

lemma hess {X : ℝ → V 4} {v : V 4} (hx : HasDerivAt X v 0)
    {f : V 4 → ℝ} (hf : ContDiffAt ℝ 2 f (X 0)) {d : ℝ}
    (hd : HasDerivAt (fun t => fderiv ℝ f (X t) v) d 0) (g : Rep) :
    bil (hessian g f (X 0)) v v = d + fderiv ℝ f (X 0) (accel g (X 0) v) := by
  have he : d = ∑ j, v j * fderiv ℝ (pd j f) (X 0) v := by
    apply hd.unique
    simp only [fderiv_apply_eq_sum_pd f, smul_eq_mul]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hj := (hf.pd (m := 1) j le_rfl).differentiableAt one_ne_zero
    exact (hj.hasFDerivAt.comp_hasDerivAt _ hx).const_mul _
  rw [he, accel, map_neg, ← sub_eq_add_neg]
  simp only [bil, dotProduct, Matrix.mulVec, hessian, Matrix.of_apply, fderiv_apply_eq_sum_pd,
    christApply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma einstein_schouten {g : Rep} {p : V 4} (hg : Coord.IsMetricAt 2 g p)
    (hr : ricci g p = (-3 : ℝ) • g p) :
    schouten g p = (-1 / 2 : ℝ) • g p := by
  have hs : scalar g p = -12 := by
    calc
      _ = ∑ i, -3 * ((g p)⁻¹ * g p) i i := by
        rw [scalar, hr]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul, hg.isSymm.apply i j]
        ring
      _ = _ := by norm_num [Matrix.nonsing_inv_mul _ hg.isUnit_det]
  rw [schouten, hr, hs, ← sub_smul, smul_smul]
  norm_num

def omega (p : V 4) := cos (χ p)

lemma cd_omega {p : V 4} (hp : 0 < χ p) : ContDiffAt ℝ 2 omega p :=
  (cd_χ hp).cos.of_le (by decide)

lemma d_omega {p : V 4} (hp : 0 < χ p) (v : V 4) :
    fderiv ℝ omega p v = -sin (χ p) * drift (pole p) v := by
  rw [← fderiv_χ hp]
  unfold omega
  rw [fderiv_cos ((cd_χ hp).differentiableAt (by simp))]
  rfl

lemma hess_omega {p : V 4} (hp : 0 < χ p) (g : Rep) (v : V 4) :
    bil (hessian g omega p) v v =
      -(cos (χ p) * drift (pole p) v ^ 2) - sin (χ p) * second p v (accel g p v) := by
  obtain ⟨X, rfl, hx⟩ := curve p v
  have he : (fun t => fderiv ℝ omega (X t) v) =ᶠ[𝓝 0]
      fun t => -sin (χ (X t)) * drift (pole (X t)) v := by
    filter_upwards [(deriv_χ hx hp).continuousAt.eventually (lt_mem_nhds hp)] with t ht
    exact d_omega ht _
  rw [hess hx (cd_omega hp)
    (((deriv_χ hx hp).sin.neg.mul (curve_drift hx hp v)).congr_of_eventuallyEq he),
    d_omega hp, second]
  simp only [Pi.neg_apply]
  ring

@[expose] public def normalSq (n : V 3) (G : Mat 4 4) : ℝ := bil G⁻¹ (radial n) (radial n)

public lemma drift_eq (n : V 3) (v : V 4) : drift n v = radial n ⬝ᵥ v := by
  symm
  rw [dotProduct, Fin.sum_univ_succ, radial]
  simp [drift, dotProduct, sp_apply]

lemma p_omega {p : V 4} (hp : 0 < χ p) :
    (fun j => pd j omega p) = -sin (χ p) • radial (pole p) := by
  ext
  rw [pd, d_omega hp, drift_eq, dotProduct_single_one]
  rfl

lemma norm_omega {p : V 4} (hp : 0 < χ p) (h : Rep) :
    ∑ i, pd i omega p * gradUp h omega p i =
      sin (χ p) ^ 2 * normalSq (pole p) (h p) := by
  change bil (h p)⁻¹ (fun j => pd j omega p) (fun j => pd j omega p) = _
  rw [p_omega hp, bil_smul_smul, neg_sq, normalSq]

public lemma cos_good {x : ℝ} (h : x ∈ Ioo 0 (π / 2)) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩

lemma conformal (h : Rep) {p : V 4} (hp : χ p ∈ Ioo 0 (π / 2)) :
    ∀ᶠ q in 𝓝 p, h q = omega q ^ 2 • phys h q :=
  (continuous_χ.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)).mono fun _ hq => compact_eq h hq

section
variable [Canvas.API] [ConformalAPI]

lemma compact_schouten {h : Rep} {p : V 4} (hp : χ p ∈ Ioo 0 (π / 2))
    (hs : Canvas.Solution 1 ∞ h p) (v : V 4) :
    bil (schouten h p) v v =
      drift (pole p) v ^ 2 + tan (χ p) * second p v (accel h p v) -
      (1 - sin (χ p) ^ 2 * normalSq (pole p) (h p)) * bil (phys h p) v v / 2 := by
  have hc := cos_good hp
  have hg := (phys_reg hs hp.2).1.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have he := congrArg (fun G => bil G v v)
    (((metric_of_solution hs).of_le (by decide)).conformal_schouten hg
      (cd_omega hp.1) hc.ne' (conformal h hp))
  have hr : ricci (phys h) p = (-3 : ℝ) • phys h p := by
    simpa using hs.ricci ((one_mul _).trans_lt hp.2)
  simp only [sub_bil, smul_bil, einstein_schouten hg hr, hess_omega hp.1,
    norm_omega hp.1] at he
  have hb : bil (h p) v v = cos (χ p) ^ 2 * bil (phys h p) v v := by rw [compact_eq h hp, smul_bil]
  rw [hb, omega] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
  have ht := (eq_div_iff hc.ne').mp (tan_eq_sin_div_cos (χ p))
  linear_combination -he / 2 - cos (χ p) * second p v (accel h p v) * ht

public lemma scale_eq {h : Rep} {p : V 4} (hp : χ p ∈ Ioo 0 (π / 2))
    (hs : Canvas.Solution 1 ∞ h p) (v : V 4) :
    scaleAccel (χ p) (drift (pole p) v) (second p v (accel (phys h) p v)) =
      bil (schouten h p) v v -
        (1 + sin (χ p) ^ 2 * normalSq (pole p) (h p)) * -bil (phys h p) v v / 2 := by
  have hc := cos_good hp
  have hg := (phys_reg hs hp.2).1.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  have he := congrArg (fun w => radial (pole p) ⬝ᵥ w)
    (((metric_of_solution hs).of_le (by decide)).conformal_christApply hg
      ((cd_omega hp.1).of_le (by decide)) hc.ne' (conformal h hp) v v)
  have hb : bil (h p) v v = cos (χ p) ^ 2 * bil (phys h p) v v := by rw [compact_eq h hp, smul_bil]
  rw [scaleAccel, compact_schouten hp hs]
  simp only [second, accel, drift_eq, dotProduct_neg, normalSq, bil]
  simp only [d_omega hp.1, gradUp, p_omega hp.1, Matrix.mulVec_smul, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hb, drift_eq] at he
  have ht := (eq_div_iff hc.ne').mp (tan_eq_sin_div_cos (χ p))
  rw [omega, bil] at he
  rw [← ht] at he ⊢
  apply mul_left_cancel₀ hc.ne'
  linear_combination tan (χ p) * he

end

/-! ## The empty model -/

open Canvas (emptyMetric EmptyAPI)
section
variable [EmptyAPI]

lemma empty_metric (p v w : V 4) :
    bil (emptyMetric p) v w = bil (eta 4) v w + (sinc (χ p)^2 - 1) * screen (pole p) v w := by
  rw [EmptyAPI.bil_eq, bil_eta]
  rfl

public lemma empty_warp (p v w : V 4) :
    bil (emptyMetric p) v w =
      -(τ v * τ w) + drift (pole p) v * drift (pole p) w + sinc (χ p)^2 * screen (pole p) v w := by
  rw [empty_metric, bil_eta, τ, τ, screen]
  ring

public lemma empty_energy (p v : V 4) : energy emptyMetric p v = τ v := by
  rw [energy, empty_warp, τ_vertical, drift_vertical, screen_vertical]
  ring

public lemma empty_radial {p : V 4} (hp : 0 < χ p) (v : V 4) :
    bil (emptyMetric p) (radial (pole p)) v = drift (pole p) v := by
  have hu := pole_unit hp
  rw [empty_warp, τ_radial, drift_radial hu, screen_radial hu]
  ring

public lemma empty_normal {p : V 4} (hp : χ p ∈ Ioc 0 (π / 2)) :
    normalSq (pole p) (emptyMetric p) = 1 := by
  have hg := (Canvas.EmptyAPI.valid hp.2).sliced
  rw [normalSq, bil, ← drift_eq, ← empty_radial hp.1, bil, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_ne), Matrix.one_mulVec, ← drift_eq,
    drift_radial (pole_unit hp.1)]

omit [EmptyAPI] in
lemma sin_sinc {x : ℝ} (hx : 0 < x) : sin x = sinc x * x :=
  ((eq_div_iff hx.ne').mp (sinc_of_ne_zero hx.ne')).symm

omit [EmptyAPI] in
lemma deriv_sinc {x : ℝ → ℝ} {d : ℝ} (hx : HasDerivAt x d 0) (hp : 0 < x 0) :
    HasDerivAt (fun t => sinc (x t)) ((cos (x 0) - sinc (x 0)) * d / x 0) 0 := by
  have he : (fun t => sinc (x t)) =ᶠ[𝓝 0] (fun t => sin (x t) / x t) := by
    filter_upwards [hx.continuousAt.eventually (lt_mem_nhds hp)] with t ht
      using sinc_of_ne_zero (ne_of_gt ht)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  refine (hx.sin.div hx hp.ne').congr_deriv ?_
  rw [sin_sinc hp]
  field_simp

lemma empty_deriv {p : V 4} (hp : 0 < χ p) (u v w : V 4) :
    bil (fderiv ℝ emptyMetric p u) v w =
      let n := pole p
      let b := sinc (χ p)
      2 * b * (cos (χ p) - b) * drift n u * screen n v w / χ p -
        (b^2 - 1) * (screen n u v * drift n w + drift n v * screen n u w) / χ p := by
  obtain ⟨X, rfl, hx⟩ := curve p u
  have hb := curve_bil hx (EmptyAPI.smooth.contDiffAt.differentiableAt (by simp)) v w
  have hk : HasDerivAt (fun t => screen (pole (X t)) v w) _ 0 :=
    ((curve_drift hx hp v).mul (curve_drift hx hp w)).const_sub (sp v ⬝ᵥ sp w)
  have hd := deriv_sinc (deriv_χ hx hp) hp
  simp only [empty_metric] at hb
  rw [hb.unique ((((hd.pow 2).sub_const _).mul hk).const_add _)]
  norm_num [Pi.pow_apply]
  ring

public lemma empty_forcing {p : V 4} (hp : 0 < χ p) (v : V 4) :
    forcing emptyMetric p v = 0 := by
  rw [forcing, empty_deriv hp]
  simp [screen_vertical, drift_vertical]

lemma empty_second [CurvatureAPI] {p : V 4} (hp : χ p ∈ Ioo 0 (π / 2)) (v : V 4) :
    second p v (accel emptyMetric p v) =
      cos (χ p) * sinc (χ p) * screen (pole p) v v / χ p := by
  have hu := pole_unit hp.1
  have hg : Coord.IsMetricAt 1 emptyMetric p :=
    (metric_of_solution (EmptyAPI.valid hp.2.le).toSolution).of_le (by decide)
  rw [second, ← empty_radial hp.1, accel, bil_neg_right, hg.bil_christApply]
  have he : screen (pole p) v (radial (pole p)) = 0 := by rw [screen_comm, screen_radial hu]
  simp only [empty_deriv hp.1, drift_radial hu, screen_radial hu, he]
  ring

public lemma empty_schouten [CurvatureAPI] [ConformalAPI] [Canvas.API]
    {p : V 4} (hp : χ p ∈ Ioo 0 (π / 2)) (v : V 4) :
    bil (schouten emptyMetric p) v v = τ v ^ 2 + bil (emptyMetric p) v v / 2 := by
  have hc := cos_good hp
  have hr := hp.1
  rw [compact_schouten hp (EmptyAPI.valid hp.2.le).toSolution, empty_normal ⟨hr, hp.2.le⟩,
    empty_second hp, mul_one,
    show 1 - sin (χ p)^2 = cos (χ p)^2 by linarith only [sin_sq_add_cos_sq (χ p)],
    ← smul_bil, ← compact_eq emptyMetric hp, empty_warp, tan_eq_sin_div_cos, sin_sinc hr]
  field_simp
  ring

lemma empty_pos {p v : V 4} (hp : 0 < χ p) (hv : 0 < τ v) :
    0 < τ v ^ 2 + bil (emptyMetric p) v v / 2 := by
  have hk := screen_nonneg (pole_unit hp) v
  rw [empty_warp]
  nlinarith only [sq_pos_of_pos hv, mul_nonneg (sq_nonneg (sinc (χ p))) hk,
    sq_nonneg (drift (pole p) v)]

end

/-! ## Sufficient conditions for the tests -/

section
variable {m μ x d d' u u' e f : ℝ}

lemma tests_inner (hx : 0 < x) (hr : x / m < 2.91)
    (h : x * u ^ 2 < x / m * d * (u + 2 * d) -
      (2.91 - x / m) * (x * u' + 2 * (x * d')) - 100 * (x * d')) :
    Tests m μ x d d' u u' e f := by
  refine ⟨fun _ => ?_, fun hh => by linarith only [hr, hh],
    fun hh => by exfalso; linarith only [hr, hh]⟩
  apply (mul_lt_mul_iff_right₀ hx).mp
  linear_combination h

lemma tests_small (hm : 0 < m) (hx : 0 < x) (hr : 3.04 < x / m) (hμ : 0 ≤ μ)
    (hu : 0 < u) (he : m * u < e)
    (h : m * u * e ^ 2 + (tan x / x * d) * (x * f) + (m / x * √μ) * |x * f| <
      e * (scaleAccel x d d' + 4 * μ - m ^ 2 * μ)) :
    Tests m μ x d d' u u' e f := by
  have hp := (mul_pos hm hu).trans he
  refine ⟨fun hh => by linarith only [hr, hh], fun _ => hp, ?_⟩
  intro _ α hα A
  have hb : |α| ≤ m * √μ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [sq_abs, mul_pow, sq_sqrt hμ]
  have hf : A * f ≤ tan x / x * d * (x * f) + m / x * √μ * |x * f| := by
    calc
      _ = tan x * d * f + α * f := add_mul _ _ _
      _ ≤ tan x * d * f + m * √μ * |f| := by
        gcongr 1
        apply (le_abs_self _).trans
        rw [abs_mul]
        gcongr
      _ = _ := by rw [abs_mul, abs_of_pos hx]; field_simp
  linear_combination h + A ^ 2 * he + e * hα + hf

lemma tests_big (hm : 0 < m) (hr : 3.04 < x / m) (hu : 0 < u)
    (he : 2 * (m * u) < e) {p : ℝ}
    (h : m * u * e ^ 3 + f ^ 2 / 2 < e ^ 2 * p)
    (hb : p ≤ scaleAccel x d d' + 4 * μ - m ^ 2 * μ) :
    Tests m μ x d d' u u' e f := by
  have hp : 0 < e := lt_trans (by positivity) he
  refine ⟨fun hh => by linarith only [hr, hh], fun _ => hp, ?_⟩
  intro _ α hα A
  apply (mul_lt_mul_iff_right₀ hp).mp
  linear_combination h + (e * A ^ 2 / 2) * he + e ^ 2 * hb + e ^ 2 * hα +
    sq_nonneg (e * A - f) / 2

end

/-! ## Rewriting scaled observables -/

lemma scaled_second {p : V 4} (hp : 0 < χ p) (v : V 4) (g : Rep) :
    χ p * second p v (accel g p v) =
      screen (pole p) v v + drift (pole p) (push (g p) (χ p • fderiv ℝ g p) v) := by
  rw [second, mul_add, mul_div_cancel₀ _ hp.ne', push_eq, drift_eq, drift_eq,
    dotProduct_smul, smul_eq_mul]

lemma scaled_time (p v : V 4) (g : Rep) :
    χ p * τ (accel g p v) = τ (push (g p) (χ p • fderiv ℝ g p) v) := by
  rw [push_eq]
  simp [τ]

lemma expansion_eq (p v w : V 4) (g : Rep) :
    expansion g p v w =
      screen (pole p) w w * bil (g p) v (radial (pole p)) +
        bil (g p) v (push (g p) (χ p • fderiv ℝ g p) w) := by
  rw [expansion, push_eq, bil_smul_right]

end

open Ultra.Extensions
open Zone Real _root_.Set _root_.Filter Ultra
sb_fix_matrix
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Convergence tools -/

abbrev Arrives (f : Hy Rep) (p : Hy (V 4)) (g : Rep) (q : V 4) :=
  TendsJet 2 uf @f @p g q

lemma arrives_perturb {f k : Hy Rep} {p : Hy (V 4)} {g : Rep} {q : V 4}
    (h : ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (f - k) p)
    (hk : Arrives k p g q) : Arrives f p g q := by
  obtain ⟨A, ha, hd⟩ := h
  have he : Arrives (f - k) p 0 q := by
    refine ⟨contDiffAt_const, (hd 2).cd, fun j hj => ?_⟩
    rw [iteratedFDeriv_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr
      ((Budget.bound_base.mp ((hd 2).iter (.of_forall hj))).trans_strict ha))
  refine (he.add hk).congr (.of_forall fun _ => .of_forall fun y => ?_)
    (.of_forall fun y => zero_add _)
  exact sub_add_cancel _ _

lemma arrives_stationary {p : Hy (V 4)} {y : V 3} {g : Rep}
    (hy : Near (𝓝 y) (sp p)) (hg : ContDiffAt ℝ ∞ g (tx 0 y))
    (he : ∀ z w, sp z = sp w → g z = g w) :
    Arrives g p g (tx 0 y) := by
  have hp := hy.map_nhds (f := fun z => tx 0 z) (continuousAt_const.tx continuousAt_id)
  refine (((hg.of_le (by norm_num)).tendsJet hp.tendsto).move @p).congr
    (.of_forall fun i => .of_forall fun z => he _ _ ?_) .rfl
  simp [sp_add, sp_sub]

lemma arrives_d {p : Hy (V 4)} {q : V 4} {f : Hy Rep} {g : Rep}
    (h : Arrives f p g q) :
    Near (𝓝 (fderiv ℝ g q)) (fderiv ℝ f p) :=
  h.tendsto_fderiv (by decide)

lemma arrives_val {p : Hy (V 4)} {q : V 4} {f : Hy Rep} {g : Rep}
    (h : Arrives f p g q) :
    Near (𝓝 (g q)) (f p) :=
  h.tendsto

def ric (a : T3 4) (da : V 4 →L[ℝ] T3 4) : Mat 4 4 :=
  Matrix.of fun j l => ∑ i,
    (da (Pi.single i 1) i l j - da (Pi.single l 1) i i j +
      ∑ k, (a i i k * a k l j - a i l k * a k i j))

lemma ric_cont : Continuous (fun p : T3 4 × (V 4 →L[ℝ] T3 4) => ric p.1 p.2) := by
  refine continuous_matrix fun i j => ?_
  simp only [ric, Matrix.of_apply]
  fun_prop

def sch (G R : Mat 4 4) : Mat 4 4 :=
  (1 / 2 : ℝ) • (R - ((∑ i, ∑ j, G⁻¹ i j * R i j) / 6) • G)

lemma sch_cont {G : Mat 4 4} (h : G.det ≠ 0) (R : Mat 4 4) :
    ContinuousAt (fun p : Mat 4 4 × Mat 4 4 => sch p.1 p.2) (G, R) := by
  have hc : Continuous (fun p : Mat 4 4 × Mat 4 4 => ∑ i, ∑ j, p.1 i j * p.2 i j) := by fun_prop
  unfold sch
  have hi : ContinuousAt (fun p : Mat 4 4 × Mat 4 4 => p.1⁻¹) (G, R) :=
    continuousAt_fst.matrix_inv h
  exact ContinuousAt.smul (show ContinuousAt (fun _ => (1 / 2 : ℝ)) (G, R) from continuousAt_const)
    (continuousAt_snd.sub (((hc.continuousAt.comp
      (hi.prodMk continuousAt_snd)).div_const 6).smul continuousAt_fst))

lemma arrives_schouten {p : Hy (V 4)} {q : V 4} {f : Hy Rep} {g : Rep}
    (h : Arrives f p g q) (hd : (g q).det ≠ 0) :
    Near (𝓝 (Coord.schouten g q)) (Coord.schouten f p) := by
  have ha : TendsJet 1 uf (fun i => Coord.christ (@f i)) @p (Coord.christ g) q :=
    ((h.of_le (by decide)).prodMk (h.fderiv_right le_rfl)).post
      ((gamma_cd hd _).of_le (by simp))
  have hr : Near (𝓝 (Coord.ricci g q)) (Coord.ricci f p) := by
    have hh := ric_cont.continuousAt.tendsto.comp
      (ha.tendsto.prodMk_nhds (ha.tendsto_fderiv le_rfl))
    exact hh
  have hh := ((arrives_val h).prodMk hr).map_nhds (sch_cont hd _)
  exact hh

local notation:50 x:51 " ⇝ " a:51 => Near (𝓝 a) x

section
variable {G : Hy (Mat 4 4)} {G₀ : Mat 4 4} {D : Hy Grad} {D₀ : Grad}
  {v w : Hy (V 4)} {v₀ w₀ : V 4} {n : Hy (V 3)} {n₀ : V 3}

lemma lim_bil (hg : G ⇝ G₀) (hv : v ⇝ v₀) (hw : w ⇝ w₀) :
    bil G v w ⇝ bil G₀ v₀ w₀ :=
  (hg.prodMk (hv.prodMk hw)).map_nhds
    (continuousAt_fst.bil continuousAt_snd.fst continuousAt_snd.snd)

lemma lim_τ (hv : v ⇝ v₀) : τ v ⇝ τ v₀ :=
  (hv.apply 0).neg

lemma lim_radial (hn : n ⇝ n₀) : radial n ⇝ radial n₀ :=
  hn.map_nhds (continuousAt_const.tx continuousAt_id)

lemma lim_drift (hn : n ⇝ n₀) (hv : v ⇝ v₀) :
    drift n v ⇝ drift n₀ v₀ :=
  (hn.prodMk hv).map_nhds
    (continuousAt_fst.dotProduct (continuous_sp.continuousAt.comp continuousAt_snd))

lemma lim_screen (hn : n ⇝ n₀) (hv : v ⇝ v₀) :
    screen n v v ⇝ screen n₀ v₀ v₀ :=
  (hv.map_nhds (continuous_sp.continuousAt.dotProduct continuous_sp.continuousAt)).sub
    ((lim_drift hn hv).mul (lim_drift hn hv))

lemma lim_work (hd : D ⇝ D₀) (hv : v ⇝ v₀) : work D v ⇝ work D₀ v₀ :=
  (lim_bil (hd.clm_apply (.const vertical)) hv hv).div (.const 2) (by norm_num)

lemma lim_normal (hn : n ⇝ n₀) (hg : G ⇝ G₀) (he : G₀.det ≠ 0) :
    normalSq n G ⇝ normalSq n₀ G₀ :=
  lim_bil (hg.map_nhds (continuousAt_id.matrix_inv he)) (lim_radial hn) (lim_radial hn)

lemma lim_push (hg : G ⇝ G₀) (hd : D ⇝ D₀) (hv : v ⇝ v₀) (he : G₀.det ≠ 0) :
    push G D v ⇝ push G₀ D₀ v₀ := by
  have hc : Continuous (fun p : T3 4 × V 4 =>
      (fun i => -∑ j, ∑ k, p.1 i j k * p.2 j * p.2 k : V 4)) := by
    clear * -
    fun_prop
  exact (((hg.prodMk hd).map_nhds (gamma_cd he _).continuousAt).prodMk hv).map_nhds hc.continuousAt

end

lemma limited {z : Hy ℝ} {r : ℝ} (hz : z ⇝ r) : z ≲ 1 := by
  obtain ⟨C, -, h⟩ := hz.bounded
  refine .of_at C (h.mono fun hb => ?_)
  rw [abs_one, mul_one]
  exact hb.le

lemma substantial {z : Hy ℝ} {r : ℝ} (hz : z ⇝ r) (hr : r ≠ 0) : 1 ≲ z :=
  of_not_not fun h => hr (hz.unique (near_zero_iff.mpr h))

lemma strict_ratio {x y : Hy ℝ} (hy : Ev (0 < y)) (hr : x / y ⇝ 0) : x ≺ y := by
  rintro ⟨C, _, h⟩
  apply near_zero_iff.mp hr
  apply Bound.of_at C
  filter_upwards [h, hy] with i h hy
  rw [abs_one, abs_div, ← mul_div_assoc, one_le_div (abs_pos.mpr hy.ne')]
  exact h

lemma lim_pole {p : Hy (V 4)} {y : V 3} (hs : sp p ⇝ y) (hy : 0 < rad y) :
    pole p ⇝ pole (tx 0 y) := by
  rw [pole, sp_tx]
  exact hs.map_nhds ((differentiableAt_dir (rad_pos_iff.mp hy)).continuousAt)

lemma space_limit {p : Hy (V 4)} {x : ℝ} (hx : χ p ⇝ x) :
    ∃ y, rad y = x ∧ sp p ⇝ y := by
  obtain ⟨y, -, hy⟩ := (isCompact_rad_le (n := 3) (x+1)).exists_near (x := sp p)
    ((hx.ev_lt (.const _) (lt_add_one _)).mono fun h => h.le)
  exact ⟨y, (hy.map_nhds continuous_rad.continuousAt).unique hx, hy⟩

lemma affine_deriv {g : Rep} {q p : V 4} {L : V 4 → V 4} {r : ℝ}
    (hg : DifferentiableAt ℝ g p) (he : L q = p)
    (hl : HasFDerivAt L (r • ContinuousLinearMap.id ℝ (V 4)) q) :
    fderiv ℝ (fun z => g (L z)) q = r • fderiv ℝ g p := by
  subst p
  change fderiv ℝ (g ∘ L) q = _
  rw [(hg.hasFDerivAt.comp q hl).fderiv]
  ext v : 1
  exact map_smul (fderiv ℝ g (L q)) r v

variable [Request] [Design]
open Align (win corePhysical outerTube World)

section
variable [Moment]

lemma corePhysical_eq (g : Rep) : corePhysical g = fun q => phys g (m • q) := by
  have he := Canvas.phys_dilate 1 m_pos g
  rw [one_mul] at he
  exact he

def zoom (p : V 4) : V 4 := m⁻¹ • p

lemma unzoom (p : V 4) : m • zoom p = p := smul_inv_smul₀ m_pos.ne' _

lemma r_zoom (p : V 4) : χ (zoom p) = χ p / m := by
  rw [zoom, χ, sp_smul, rad_smul, abs_of_pos (inv_pos.mpr m_pos), χ, div_eq_inv_mul]

lemma pole_zoom (p : V 4) : pole (zoom p) = pole p := by
  rw [zoom, pole, sp_smul, dir_smul (inv_pos.mpr m_pos)]
  rfl

end

variable [Scene]

lemma small : m ⇝ 0 :=
  near_zero_iff.mpr
    ((Bound.of_le (.of_forall m_pos.le)
      (.of_forall ((m_lt_M.trans M_lt_h).trans h_lt_d).le)).trans_strict d_small)

/-- Specifications of an arbitrary test point and velocity. -/
structure Cell (δ : ℝ) (g : Hy Rep) (p v : Hy (V 4)) (v₀ : V 4) : Prop where
  delta : δ ∈ Ioc 0 0.01
  world : World δ g
  loc : Ev (χ p ∈ Ico (low δ) (π / 2))
  lim : v ⇝ v₀
  norm : ‖v₀‖ = 1
  vel : Ev (0 < τ v)
  causal : Ev (bil (phys g p) v v ≤ 0)

namespace Cell
variable {δ : ℝ} {g : Hy Rep} {p v : Hy (V 4)} {v₀ : V 4}
  (c : Cell δ g p v v₀) {n : V 3} {ρ : ℝ} {G : Mat 4 4} {D : Grad}
include c

lemma pos : Ev (0 < χ p) := by
  obtain ⟨_, hb⟩ := c.delta
  exact c.loc.mono fun hl => lt_of_lt_of_le (mul_pos m_pos (by linarith)) hl.1

lemma interior : Ev (χ p ∈ Ioo 0 (π / 2)) :=
  (c.pos.and c.loc).mono fun h => ⟨h.1, h.2.2⟩

lemma wide : Ev (p ∈ outerTube δ) := by
  have hd := c.delta.1
  exact c.loc.mono fun h =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) m_pos.le) h.1, h.2.le⟩

lemma lower_radius : Ev (1.9 ≤ χ p / m) := by
  have hd := c.delta.2
  exact c.loc.mono fun h => (le_div_iff₀ m_pos).mpr (le_trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) m_pos.le) h.1)

lemma solution : Ev (Canvas.Solution 1 ∞ g p) :=
  (c.world.solution.and c.wide).mono fun h => h.1 p h.2

lemma diff [Canvas.API] : Ev (DifferentiableAt ℝ (phys g) p) :=
  (c.solution.and c.loc).mono fun h =>
    (phys_reg h.1 h.2.2).1.contDiffAt.differentiableAt (by simp)

lemma τ_nonneg : 0 ≤ τ v₀ :=
  (Near.const 0).le (lim_τ c.lim) (c.vel.mono fun h => h.le)

lemma outside (hr : Ev (2.91 ≤ χ p / m)) (hp : Ev (Pass m g p v)) :
    Ev (Checks δ g p v) := by
  have hd := c.delta.1
  filter_upwards [hr, hp] with i hr hp
  have hi : high δ < χ p := lt_of_lt_of_le (by
      rw [high, mul_comm 2.91]
      exact mul_lt_mul_of_pos_left (by linarith) m_pos)
    ((le_div_iff₀ m_pos).mp hr)
  exact ⟨hp, fun hb => (hi.not_ge hb).elim, fun hb => (hi.not_ge hb).elim⟩

lemma ring (hl : Ev (2.91 ≤ χ p / m)) (hr : Ev (χ p / m ≤ 3.04)) :
    Ev (Checks δ g p v) := by
  apply c.outside hl
  filter_upwards [hl, hr] with i hl hr
  exact ⟨fun h => (hl.not_gt h).elim, fun h => (hr.not_gt h).elim,
    fun h => (hr.not_gt h).elim⟩

/-! ## Macroscopic -/

lemma large [Canvas.API] [Canvas.EmptyAPI] [ConformalAPI] [CurvatureAPI]
    {x : ℝ} (hx : χ p ⇝ x) (hx0 : 0 < x) :
    Ev (Checks δ g p v) := by
  have hr : Ev (3.04 < χ p / m) :=
    (((Near.const 3.04).mul small).ev_lt hx (by simpa)).mono
      fun h => (lt_div_iff₀ m_pos).mpr h
  apply c.outside (hr.mono fun h => (le_of_lt (lt_trans (by norm_num) h)))
  obtain ⟨y, hy, hs⟩ := space_limit hx
  let q := tx 0 y
  have hq : χ q ∈ Ioc 0 (π / 2) := by
    rw [χ, sp_tx, hy]
    exact ⟨hx0, hx.le (.const _) (c.loc.mono fun h => h.2.le)⟩
  have hg := (Canvas.EmptyAPI.valid hq.2).sliced
  have hb : Arrives Canvas.emptyMetric p Canvas.emptyMetric q :=
    arrives_stationary hs Canvas.EmptyAPI.smooth.contDiffAt fun _ _ => Canvas.emptyMetric_eq_of_sp
  have ha := arrives_perturb (c.world.macro_limit (substantial hx hx0.ne')
    (c.loc.mono fun h => h.2.le)) hb
  have hval := arrives_val ha
  have ht : 0 < τ v₀ := by
    refine τ_pos hg c.norm c.τ_nonneg ((lim_bil hval c.lim c.lim).le (.const _) ?_)
    filter_upwards [c.causal, c.interior] with i hc hi
    rw [compact_eq g hi, smul_bil]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc
  have hu := lim_τ c.lim
  have he : energy g p v ⇝ τ v₀ := by
    rw [← empty_energy q v₀]
    exact lim_bil hval (.const _) c.lim
  have hf : forcing g p v ⇝ 0 := by
    rw [← empty_forcing hq.1 v₀]
    exact lim_work (arrives_d ha) c.lim
  have hn := lim_normal (lim_pole hs (hy.symm ▸ hx0)) hval hg.det_ne
  rw [empty_normal hq] at hn
  have hP := lim_bil (arrives_schouten ha hg.det_ne) c.lim c.lim
  have hP0 : 0 < bil (Coord.schouten Canvas.emptyMetric q) v₀ v₀ := by
    rw [(lim_bil (arrives_schouten hb hg.det_ne) c.lim c.lim).eq_of_eq
      ((hu.pow 2).add ((lim_bil (arrives_val hb) c.lim c.lim).div (.const 2) (by norm_num)))
      (c.interior.mono fun h => empty_schouten h v)]
    exact empty_pos hq.1 ht
  have test₁ := ((Near.const 2).mul (small.mul hu)).ev_lt he (by simpa)
  have test₂ := (((small.mul hu).mul (he.pow 3)).add
    ((hf.pow 2).div (.const 2) (by norm_num))).ev_lt
    ((he.pow 2).mul hP) (by
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero]
      exact mul_pos (sq_pos_of_pos ht) hP0)
  have test₃ := ((((hx.map_nhds continuous_sin.continuousAt).pow 2).mul hn).add
    ((Near.const 2).mul (small.pow 2))).ev_lt (.const 7) (by
      nlinarith only [sin_sq_add_cos_sq x, sq_nonneg (cos x)])
  filter_upwards [hr, test₁, test₂, test₃, c.vel, c.causal, c.solution, c.interior]
    with i hr h₁ h₂ h₃ hv hc hs hi
  apply tests_big m_pos hr hv h₁ h₂
  rw [scale_eq hi hs]
  have hμ := neg_nonneg.mpr hc
  linear_combination (-bil (phys g p) v v / 2) * h₃

/-! ## Microscopic profile -/

structure Focus (g : Hy Rep) (p : Hy (V 4)) (n : V 3) (ρ : ℝ)
    (G : Mat 4 4) (D : Grad) : Prop where
  pole : pole p ⇝ n
  val : phys g p ⇝ G
  grad : (χ p • fderiv ℝ (phys g) p) ⇝ D
  profile : Profile n ρ G D

lemma ann [Canvas.API] (hx : χ p ⇝ 0) (hr : m / χ p ⇝ 0) :
    ∃ n G D, Focus g p n 0 G D := by
  have hk : Ev (rad (pole p) = 1) := c.pos.mono fun h => rad_eq_one.mpr (pole_unit h)
  obtain ⟨n, hn, hl⟩ := (isCompact_rad_eq 1).exists_near hk
  have ha : Arrives (fun q => phys g (win p q)) 0 (fun _ => eta 4) 0 :=
    arrives_perturb (c.world.ann_limit (strict_ratio c.pos hr) (near_zero_iff.mp hx)) TendsJet.fixed
  refine ⟨n, _, _, hl, (arrives_val ha).congr (.of_forall ?_), ?_, flat_profile (rad_eq_one.mp hn)⟩
  · simp
  · have hd := arrives_d ha
    simp at hd
    apply hd.congr
    filter_upwards [c.diff] with i hi
    refine affine_deriv hi (Align.win_zero p) ?_
    exact (((hasFDerivAt_id (𝕜 := ℝ) (0 : V 4)).const_smul (χ p)).const_add p)

open Align (EndAPI schw)

lemma core_model [Canvas.API] [CurvatureAPI] [EndAPI]
    {r : ℝ} (hr : χ p / m ⇝ r) (hr0 : 0 < r) (hne : r ≠ 3) :
    ∃ n G D, Focus g p n r⁻¹ G D := by
  have hz : χ (zoom p) ⇝ r := hr.congr (.of_forall (r_zoom p).symm)
  obtain ⟨y, hy, hs⟩ := space_limit hz
  let q := tx 0 y
  have hq : χ q = r := by rw [χ, sp_tx]; exact hy
  have hp : 0 < χ q := hq.symm ▸ hr0
  have hb : Arrives schw (zoom p) schw q :=
    arrives_stationary hs (EndAPI.smooth_schw hp)
      fun z w he => by simp only [schw, he]
  have hw : Ev (2 - 2 * δ ≤ χ (zoom p)) := c.wide.mono fun h => by
    rw [r_zoom, le_div_iff₀ m_pos, mul_comm]
    exact h.1
  have ha := arrives_perturb (c.world.core_limit hw (limited hz)
    (substantial (hz.sub (.const 3)) (sub_ne_zero.mpr hne))) hb
  refine ⟨_, _, _, (lim_pole hs (hy.symm ▸ hr0)).congr (.of_forall (pole_zoom p)),
    (arrives_val ha).congr (.of_forall ?_), (hr.smul (arrives_d ha)).congr ?_, ?_⟩
  · intro i
    simp only [corePhysical_eq, unzoom]
  · filter_upwards [c.diff] with i hi
    rw [corePhysical_eq, affine_deriv hi (unzoom p)
      ((hasFDerivAt_id (𝕜 := ℝ) (zoom p)).const_smul m), smul_smul,
      div_mul_cancel₀ _ m_pos.ne']
  · rw [← hq]
    exact schw_profile hp

lemma lim_causal (f : Focus g p n ρ G D) : bil G v₀ v₀ ≤ 0 :=
  (lim_bil f.val c.lim c.lim).le (.const _) c.causal

lemma positive (f : Focus g p n ρ G D) : 0 < τ v₀ :=
  τ_pos f.profile.sliced c.norm c.τ_nonneg (c.lim_causal f)

lemma bend (f : Focus g p n ρ G D) :
    χ p * second p v (accel (phys g) p v) ⇝ screen n v₀ v₀ + drift n (push G D v₀) :=
  ((lim_screen f.pole c.lim).add (lim_drift f.pole
    (lim_push f.val f.grad c.lim f.profile.sliced.det_ne))).congr
      (c.pos.mono fun hp => (scaled_second hp v (phys g)).symm)

/-! ## Inner -/

lemma trapped (f : Focus g p n ρ G D) (hd : drift n v₀ < 0) :
    Ev (∀ w, Angular p w → ‖w‖ = 1 → expansion (phys g) p v w < 0) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun ha => ev_imp.mpr fun hn => ?_
  obtain ⟨w₀, hw⟩ := exists_near_of_norm_le (hn.mono fun h => h.le)
  have he := f.profile.expansion_neg hd (hw.norm.eq_of_const hn)
    ((hw.apply 0).eq_of_const (ha.mono (·.1))) ((lim_drift f.pole hw).eq_of_const (ha.mono (·.2)))
  have hl := (lim_screen f.pole hw).mul (lim_bil f.val c.lim (lim_radial f.pole))
  have hr := lim_bil f.val c.lim (lim_push f.val f.grad hw f.profile.sliced.det_ne)
  filter_upwards [(hl.add hr).ev_lt (.const _) he] with i hi
  rwa [expansion_eq]

lemma inner [Canvas.API] [CurvatureAPI] [EndAPI]
    (hx : χ p ⇝ 0) (hl : Ev (χ p / m < 2.91)) : Ev (Checks δ g p v) := by
  obtain ⟨r, hr, hu⟩ := isCompact_Icc.exists_near (x := χ p / m)
    (c.lower_radius.and (hl.mono fun h => h.le))
  have hr0 : 0 < r := (by norm_num : (0:ℝ) < 1.9).trans_le hr.1
  obtain ⟨n,G,D,f⟩ := c.core_model hu hr0 ((hr.2.trans_lt (by norm_num)).ne)
  have ht := lim_τ c.lim
  have hd := lim_drift f.pole c.lim
  have ha := c.bend f
  have hb := (lim_τ (lim_push f.val f.grad c.lim f.profile.sliced.det_ne)).congr
    (.of_forall (scaled_time p v (phys g)).symm)
  have rhs := ((((hu.mul hd).mul (ht.add ((Near.const 2).mul hd)))).sub
    (((Near.const 2.91).sub hu).mul (hb.add ((Near.const 2).mul ha)))).sub
    ((Near.const 100).mul ha)
  have hp : Ev (Pass m g p v) := by
    have test := (hx.mul (ht.pow 2)).ev_lt rhs (by
      rw [zero_mul]
      exact f.profile.lower hr (mul_inv_cancel₀ hr0.ne') (c.positive f) (c.lim_causal f))
    filter_upwards [c.pos, hl, test] with i hi hl h using tests_inner hi hl h
  rcases lt_or_ge r 2 with hi | hi
  · have hv := f.profile.trapped (by rwa [← div_eq_mul_inv, one_lt_div hr0])
      (c.positive f) (c.lim_causal f)
    filter_upwards [hp, hd.ev_lt (.const _) hv, c.trapped f hv] with i hp hd he
    exact ⟨hp, fun _ => hd, fun _ => he⟩
  · filter_upwards [hp, (Near.const (2 - δ / 8)).ev_lt hu (by linarith [c.delta.1])] with i hp h
    have hi : high δ < χ p := by rw [high, mul_comm]; exact (lt_div_iff₀ m_pos).mp h
    exact ⟨hp, fun h => (hi.not_ge h).elim, fun h => (hi.not_ge h).elim⟩

/-! ## Outer, small radius -/

omit [Request] [Design] [Scene] c in
lemma cos_zero_limit (hx : χ p ⇝ 0) : cos (χ p) ⇝ 1 := by
  simpa only [cos_zero] using hx.map_nhds continuous_cos.continuousAt

lemma tan_ratio (hx : χ p ⇝ 0) : tan (χ p) / χ p ⇝ 1 := by
  have hs := hx.map_nhds continuous_sinc.continuousAt
  rw [sinc_zero] at hs
  have h := hs.div (cos_zero_limit hx) one_ne_zero
  rw [div_one] at h
  apply h.congr
  filter_upwards [c.pos] with i hi
  rw [tan_eq_sin_div_cos, sinc_of_ne_zero hi.ne', div_right_comm]

lemma lim_scale (f : Focus g p n ρ G D) (hx : χ p ⇝ 0) :
    scaleAccel (χ p) (drift (pole p) v) (second p v (accel (phys g) p v)) ⇝
      drift n v₀ ^ 2 + (screen n v₀ v₀ + drift n (push G D v₀)) := by
  have ht : tan (χ p) ⇝ 0 := by
    simpa only [tan_zero] using hx.map_nhds (continuousAt_tan.mpr (by simp))
  have h := ((((Near.const 1).add ((Near.const 2).mul (ht.pow 2))).mul
    ((lim_drift f.pole c.lim).pow 2)).add ((c.tan_ratio hx).mul (c.bend f)))
  norm_num only [zero_pow, mul_zero, add_zero, one_mul] at h
  apply h.congr
  filter_upwards [c.pos] with i hi
  rw [scaleAccel, ← mul_assoc, div_mul_cancel₀ _ hi.ne']

lemma lim_energy (f : Focus g p n ρ G D) (hx : χ p ⇝ 0) :
    energy g p v ⇝ bil G vertical v₀ := by
  have h := ((cos_zero_limit hx).pow 2).mul (lim_bil f.val (.const vertical) c.lim)
  rw [one_pow, one_mul] at h
  apply h.congr
  filter_upwards [c.interior] with i hi
  rw [energy, compact_eq g hi, smul_bil]

lemma lim_forcing [Canvas.API] (f : Focus g p n ρ G D) (hx : χ p ⇝ 0) :
    χ p * forcing g p v ⇝ 0 := by
  have h := ((cos_zero_limit hx).pow 2).mul (lim_work f.grad c.lim)
  rw [one_pow, one_mul, f.profile.work] at h
  apply h.congr
  filter_upwards [c.interior, c.solution] with i hi hg
  rw [work_eq, forcing_eq hg hi, mul_left_comm]

lemma outer [Canvas.API] [CurvatureAPI] [EndAPI]
    (hx : χ p ⇝ 0) (hr : Ev (3.04 < χ p / m)) : Ev (Checks δ g p v) := by
  have hb : Ev (m / χ p ∈ Icc 0 (1 / 3.04)) := by
    filter_upwards [c.pos, hr] with i hi hr
    refine ⟨(div_pos m_pos hi).le, (div_le_div_iff₀ hi (by norm_num)).mpr ?_⟩
    rw [one_mul, mul_comm]
    exact ((lt_div_iff₀ m_pos).mp hr).le
  obtain ⟨ρ, ⟨hρ, hle⟩, hlim⟩ := isCompact_Icc.exists_near hb
  obtain ⟨n,G,D,f⟩ : ∃ n G D, Focus g p n ρ G D := by
    rcases hρ.eq_or_lt with rfl | hpos
    · exact c.ann hx hlim
    · have hr' : χ p / m ⇝ ρ⁻¹ := (hlim.inv hpos.ne').congr (.of_forall (inv_div _ _))
      have hh : 3 < ρ⁻¹ := by rw [← one_div, lt_div_iff₀ hpos]; linarith
      simpa only [inv_inv] using c.core_model hr' (inv_pos.mpr hpos) hh.ne'
  have hm := (lim_bil f.val c.lim c.lim).neg
  have he := c.lim_energy f hx
  have hf := c.lim_forcing f hx
  have ht := small.mul (lim_τ c.lim)
  have lhs := ((ht.mul (he.pow 2)).add (((c.tan_ratio hx).mul
    (lim_drift f.pole c.lim)).mul hf)).add
      ((hlim.mul (hm.map_nhds continuous_sqrt.continuousAt)).mul
        (hf.map_nhds continuous_abs.continuousAt))
  have rhs := he.mul (((c.lim_scale f hx).add ((Near.const 4).mul hm)).sub
    ((small.pow 2).mul hm))
  have he0 := f.profile.energy_pos hρ (by linarith) (c.positive f) (c.lim_causal f)
  have test := lhs.ev_lt rhs (by
    norm_num only [zero_pow, zero_mul, mul_zero, abs_zero, add_zero, sub_zero]
    exact mul_pos he0 (f.profile.upper hρ (by linarith) (c.positive f) (c.lim_causal f)))
  apply c.outside (hr.mono fun h => le_trans (by norm_num) h.le)
  filter_upwards [c.pos, hr, c.causal, c.vel, ht.ev_lt he (by simpa), test] with i hi hr hμ hv he h
    using tests_small m_pos hi hr (neg_nonneg.mpr hμ) hv he h

lemma passes [Canvas.API] [Canvas.EmptyAPI] [ConformalAPI] [CurvatureAPI] [EndAPI] :
    Ev (Checks δ g p v) := by
  obtain ⟨x, ⟨hx0, _⟩, hx⟩ :=
    isCompact_Icc.exists_near (c.interior.mono fun h => Ioo_subset_Icc_self h)
  rcases hx0.lt_or_eq with h | rfl
  · exact c.large hx h
  · rcases ev_or.mp (.of_forall (lt_or_ge (χ p / m) 2.91)) with hl | hl
    · exact c.inner hx hl
    rcases ev_or.mp (.of_forall (lt_or_ge 3.04 (χ p / m))) with hr | hr
    · exact c.outer hx hr
    · exact c.ring hl hr

end Cell

variable [Canvas.API] [Canvas.EmptyAPI] [ConformalAPI] [CurvatureAPI] [Align.EndAPI]

lemma safe {δ : ℝ} {g : Hy Rep} (hd : δ ∈ Ioc 0 0.01) (h : World δ g) :
    Ev (Safe δ g) := by
  refine ev_forall.mpr fun p => ev_forall.mpr fun v => ev_imp.mpr fun hp => ev_imp.mpr fun hn =>
    ev_imp.mpr fun ht => ev_imp.mpr fun hv => ?_
  obtain ⟨v₀, hl⟩ := exists_near_of_norm_le (hn.mono fun h => h.le)
  exact Cell.passes ⟨hd, h, hp, hl, hl.norm.eq_of_const hn, ht, hv⟩

open Align

public theorem makeGuard [Lor.GeoAPI] [SecondAPI]
    [Arenas] [ArenaAPI] [WorldAPI] [Photon.StableAPI] : GuardAPI := by
  have hd : Arenas.δ ∈ Ioc 0 0.01 := ⟨ArenaAPI.δ_pos, ArenaAPI.δ_le⟩
  have hm := small.ev_lt (.const (1/8)) (by norm_num)
  constructor
  filter_upwards [safe hd WorldAPI.cap, hm, WorldAPI.cap.solution, Photon.StableAPI.cap]
    with i h hm hs hn using h.guard hd hm hs hn

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.Radial.makeGuard

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Radial
