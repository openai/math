module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# From angular readout to horizon dynamics

Produce north–south in a stirred spherical station. Compare PRS I.E.
We need only low modes here; both reads independently seek north–south,
but we don't tune any pole rates (compare the single-chamber construction).

`Turns.ns` gives a robust criterion for successful dynamics based on the
linearized readout at a spherical horizon. We compare chord ratios first
then derive the variation formula and its stability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

/-!
# North–south via chord ratios

Elementary criterion for angular dynamics at stirred stations. We target the height
gradient field with the station's linearized horizon drift. This file permits a small
C¹ tolerance off target in producing north–south. It is important the criterion
works for *arbitrarily small positive speed* (the equilibria can become degenerate
in the speed-zero limit).

Prove global convergence by comparing the squared chord distances to the north and
south equilibria. For the exact height field each log distance slope has a state-dependent
part that drops out in the difference. Thus off the poles the distance ratio has constant
log slope; a strict estimate is robust. We don't need an entry-time argument.
-/

section
open Geometry _root_.Filter Real _root_.Set
open scoped FastInstances Topology

variable {x y : V 3}

lemma rad3 (x : V 3) : rad x ≤ 2 * ‖x‖ := by
  apply (rad_le x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  rw [sqrt_le_iff]
  norm_num

lemma coord_le (x : V 3) : |x 0| ≤ rad x :=
  (norm_le_pi_norm x 0).trans (norm_le_rad x)

lemma dir_bound (x : V 3) (hy : y ≠ 0) :
    rad x * rad (dir x - dir y) ≤ 2 * rad (x-y) := by
  rw [← abs_of_nonneg (rad_nonneg x), ← rad_smul, smul_sub, rad_smul_dir,
    show x - rad x • dir y = x-y - (rad x - rad y) • dir y by
      rw [sub_smul, rad_smul_dir]; abel]
  apply (rad_sub_le ..).trans
  rw [rad_smul, rad_dir hy, mul_one]
  rarith [abs_rad_sub_rad_le x y]

/-- Error specified on the sphere. -/
structure Small (e : V 3 → V 3) : Prop where
  good ⦃x : V 3⦄ : rad x = 1 → DifferentiableAt ℝ (fun z => e (dir z)) x ∧
    jnorm 1 (fun z => e (dir z)) x ≤ 1/1000

variable {e : V 3 → V 3}

lemma Small.bound (h : Small e) (hx : rad x = 1) : rad (e x) ≤ 1/500 := by
  have h₁ := (norm_le_jnorm ..).trans (h.good hx).2
  rw [dir_eq hx] at h₁
  rarith [rad3 (e x), h₁]

lemma Small.diff (h : Small e) (hx : 1/2 ≤ rad x) :
    DifferentiableAt ℝ (fun z => e (dir z)) x ∧
    ‖fderiv ℝ (fun z => e (dir z)) x‖ ≤ 1/500 := by
  let r := (rad x)⁻¹
  let L := r • ContinuousLinearMap.id ℝ (V 3)
  have hr₀ : 0 < rad x := by rarith [hx]
  have hr : 0 < r := inv_pos.mpr hr₀
  have hr' : r ≤ 2 := by
    rw [show r = 1 / rad x from (one_div _).symm, div_le_iff₀ hr₀]
    rarith [hx]
  have hL : ‖L‖ ≤ 2 := by
    dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le).trans hr'
  let f := fun z => e (dir z)
  have hf : f ∘ L = f := funext fun z => congrArg e (dir_smul hr z)
  have hx' : rad (L x) = 1 := rad_dir (rad_pos_iff.mp hr₀)
  have hd := (h.good hx').1.hasFDerivAt.comp x L.hasFDerivAt
  rw [hf] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le ..).trans
  apply (mul_le_mul ((fderiv_le_jnorm le_rfl).trans (h.good hx').2) hL
    (norm_nonneg _) (by rarith)).trans
  rarith

lemma Small.lip (h : Small e) (hx : rad x = 1) (hy : rad y = 1) :
    rad (e x - e y) ≤ rad (x-y) / 10 := by
  rcases le_total (1/4) ‖x-y‖ with hxy | hxy
  · rarith [rad_sub_le (e x) (e y), h.bound hx, h.bound hy, hxy, norm_le_rad (x-y)]
  have high (z) (hz : z ∈ Metric.closedBall y (1/4)) : 1/2 ≤ rad z := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hz
    rarith [rad_sub_rad_le y z, hy, rad3 (y-z), hz]
  have hmv := (convex_closedBall y (1/4)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun z hz => (h.diff (high z hz)).1) (fun z hz => (h.diff (high z hz)).2)
    (Metric.mem_closedBall_self (by rarith)) (y := x)
    (by rwa [Metric.mem_closedBall, dist_eq_norm])
  rw [dir_eq hx, dir_eq hy] at hmv
  rarith [rad3 (e x - e y), hmv, norm_le_rad (x-y), rad_nonneg (x-y)]

lemma Small.cont (h : Small e) : ContinuousOn e {x | rad x = 1} := by
  have hc : ContinuousOn (fun z => e (dir z)) {x | rad x = 1} :=
    fun _ hx => (h.good hx).1.continuousAt.continuousWithinAt
  exact hc.congr (fun _ hx => congrArg e (dir_eq hx).symm)

/-!
## Algebraic equilibrium

Find equilibria by the fixed point equation
`p = ±dir (vertical + e p)`. For tangential error, this implies
`p 0 = ±rad (vertical + e p)`, so `aim p + e p = 0`.
-/

def vertical : V 3 := Pi.single 0 1

lemma vertical_unit : rad vertical = 1 := by
  rw [rad_eq_one]
  simp [vertical]

structure Pole (e : V 3 → V 3) (σ : ℝ) (p : V 3) : Prop where
  unit : rad p = 1
  high : 3/4 ≤ σ * p 0
  zero : aim p + e p = 0

variable {σ : ℝ}

lemma fixed (F : V 3 → V 3)
    (hF : ∀ x, rad x = 1 → rad (F x) = 1)
    (hc : ContinuousOn F {x | rad x = 1})
    (hdec : ∀ x y, rad x = 1 → rad y = 1 → rad (F x - F y) ≤ rad (x-y) / 2) :
    ∃ x, rad x = 1 ∧ F x = x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_rad_eq 1).exists_isMinOn ⟨_, vertical_unit⟩
    (continuous_rad.comp_continuousOn (hc.sub continuousOn_id))
  refine ⟨x, hx, sub_eq_zero.mp (rad_eq_zero.mp ?_)⟩
  have hb : rad (F x - x) ≤ rad (F x - x) / 2 :=
    (hmin (show F x ∈ _ from hF x hx)).trans (hdec _ _ (hF x hx) hx)
  rarith [hb, rad_nonneg (F x - x)]

lemma sign_sq (hσ : |σ| = 1) : σ * σ = 1 := by
  rw [← sq, ← sq_abs, hσ, one_pow]

lemma Small.exists_pole (h : Small e) (hσ : |σ| = 1)
    (htan : ∀ x, rad x = 1 → x ⬝ᵥ (aim x + e x) = 0) :
    ∃ p, Pole e σ p := by
  let f x := vertical + e x
  have high (x) (hx : rad x = 1) : 3/4 ≤ rad (f x) := by
    have hb := rad_sub_le (f x) (e x)
    rw [show f x - e x = vertical from add_sub_cancel_right ..] at hb
    rarith [hb, h.bound hx, vertical_unit]
  have ne (x) (hx : rad x = 1) : f x ≠ 0 := rad_pos_iff.mp (by rarith [high x hx])
  have cont : ContinuousOn f {x | rad x = 1} := continuousOn_const.add h.cont
  obtain ⟨p, hp, hfixed⟩ : ∃ p, rad p = 1 ∧ σ • dir (f p) = p := by
    apply fixed
    · intro x hx
      rw [rad_smul, hσ, rad_dir (ne x hx), one_mul]
    · intro x hx
      have hc : ContinuousWithinAt (fun z => dir (f z)) {x | rad x = 1} x :=
        (differentiableAt_dir (ne x hx)).continuousAt.comp_continuousWithinAt (cont x hx)
      exact hc.const_smul σ
    · intro x y hx hy
      rw [← smul_sub, rad_smul, hσ, one_mul]
      have hb := dir_bound (f x) (ne y hy)
      rw [show f x - f y = e x - e y from add_sub_add_left_eq_sub ..] at hb
      rarith [hb, high x hx * rad_nonneg (dir (f x) - dir (f y)), h.lip hx hy,
        rad_nonneg (x-y)]
  have hd : dir (f p) = σ • p :=
    calc dir (f p)
      _ = σ • σ • dir (f p) := by rw [smul_smul, sign_sq hσ, one_smul]
      _ = σ • p := by rw [hfixed]
  have hv : aim p + e p = (rad (f p) * σ - p 0) • p := by
    rw [sub_smul, ← smul_smul, ← hd, rad_smul_dir]
    dsimp only [aim, f, vertical]
    abel
  have ht := htan p hp
  rw [hv, dotProduct_smul, rad_eq_one.mp hp, smul_eq_mul, mul_one] at ht
  exact ⟨p, hp,
    by rarith [ht * σ, high p hp, sign_sq hσ * rad (f p)],
    by rw [hv, ht, zero_smul]⟩

/-! ## Chord comparison -/

lemma diffSq {f : ℝ → V 3} {v : V 3} {s : ℝ} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => rad (f t) ^ 2) (2 * (f s ⬝ᵥ v)) s := by
  have hd := ((contDiff_sq_rad (n := 3) (k := 1)).differentiable one_ne_zero
    (f s)).hasFDerivAt.comp_hasDerivAt s h
  rwa [fderiv_sq_rad] at hd

lemma chord_aim (hx : rad x = 1) (hy : rad y = 1) :
    2 * ((x-y) ⬝ᵥ (aim x - aim y)) = -(x 0 + y 0) * rad (x-y) ^ 2 := by
  simp only [aim, rad_sq, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_dotProduct,
    rad_eq_one.mp hx, rad_eq_one.mp hy]
  rarith [dotProduct_comm x y * (x 0 - y 0)]

lemma Small.chord (h : Small e) (hx : rad x = 1) (hy : Pole e σ y) :
    |2 * ((x-y) ⬝ᵥ (aim x + e x)) + (x 0 + y 0) * rad (x-y) ^ 2| ≤ rad (x-y)^2 / 5 := by
  have hz : aim x + e x = (aim x - aim y) + (e x - e y) := by
    rw [sub_add_sub_comm, hy.zero, sub_zero]
  rw [hz, dotProduct_add]
  have hd := abs_le.mp <| (abs_dotProduct_le (x-y) (e x - e y)).trans
    (mul_le_mul_of_nonneg_left (h.lip hx hy.unit) (rad_nonneg _))
  exact abs_le.mpr ⟨by rarith [hd.1, chord_aim hx hy.unit], by rarith [hd.2, chord_aim hx hy.unit]⟩

lemma Small.chord_sign (h : Small e) (hx : rad x = 1) (hy : Pole e σ y) (hσ : |σ| = 1) :
    σ * (2 * ((x-y) ⬝ᵥ (aim x + e x))) ≤
      -(σ * x 0 + 1/2) * rad (x-y)^2 := by
  have le_abs (z : ℝ) : σ * z ≤ |z| :=
    (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul])
  have hs := (le_abs _).trans (h.chord hx hy)
  rarith [hs, hy.high * sq_nonneg (rad (x-y)), sq_nonneg (rad (x-y))]

variable {p q : V 3} {a : ℝ}

lemma Pole.separated (hp : Pole e σ p) (hq : Pole e (-σ) q) (hσ : |σ| = 1) :
    3/2 ≤ rad (p-q) := by
  have hd : σ * (p 0 - q 0) ≤ rad (p-q) :=
    (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact coord_le (p-q))
  rarith [hp.high, hq.high, hd]

/-- Comparing the two squared distances via a monotone, compactified ratio lets
us handle all points uniformly, even those precisely on a pole. -/
lemma ratio {f g r : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (df : ∀ t, deriv f t ≤ r t * f t) (dg : ∀ t, r t * g t ≤ deriv g t)
    (p : ∀ t, 0 ≤ f t) (q : ∀ t, 0 ≤ g t) (w : ∀ t, 0 < f t + g t)
    {T : ℝ} (hT : 0 ≤ T) :
    f T * g 0 ≤ f 0 * g T := by
  have ha : Antitone (fun t => f t / (f t + g t)) := by
    apply antitone_of_hasDerivAt_nonpos fun t =>
      (hf t).hasDerivAt.div ((hf t).hasDerivAt.add (hg t).hasDerivAt) (w t).ne'
    intro t
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [Pi.add_apply]
    rarith [df t * q t, dg t * p t]
  rarith [(div_le_div_iff₀ (w T) (w 0)).mp (ha hT)]

/-- For a trajectory z following the perturbed field in direction σ, write f, g for
the squared distances from the poles near σ and -σ. Both satisfy inequalities
`f' ≤ (r-a)f`, `g' ≥ rg` with a common r depending on z, so f/g decreases exponentially. -/
lemma Small.compare (h : Small e) (ha : 0 < a)
    (hp : Pole e σ p) (hq : Pole e (-σ) q) (hσ : |σ| = 1)
    (z : ℝ → V 3) (hu : ∀ t, rad (z t) = 1)
    (hd : ∀ t, HasDerivAt z ((σ*a) • (aim (z t) + e (z t))) t)
    {T : ℝ} (hT : 0 ≤ T) :
    exp (a*T) * rad (z T - p)^2 * rad (z 0 - q)^2 ≤ rad (z 0 - p)^2 * rad (z T - q)^2 := by
  have ds (y : V 3) (t : ℝ) := diffSq ((hd t).sub_const y)
  simp only [dotProduct_smul, smul_eq_mul] at ds
  have df (t : ℝ) :=
    ((hasDerivAt_id' t).const_mul a).exp.mul (ds p t)
  let r t := a * (1/2 - σ * z t 0)
  rw [show rad (z 0 - p)^2 = exp (a*0) * rad (z 0 - p)^2 by rw [mul_zero, exp_zero, one_mul]]
  apply ratio (f := fun t => exp (a*t) * rad (z t - p)^2) (g := fun t => rad (z t - q)^2)
    (r := r) (fun t => (df t).differentiableAt) (fun t => (ds q t).differentiableAt)
    _ _ (fun t => mul_nonneg (exp_pos _).le (sq_nonneg _)) (fun _ => sq_nonneg _) _ hT
  · intro t
    apply (df t).deriv.le.trans
    dsimp only [r]
    rarith [h.chord_sign (hu t) hp hσ * ha * exp_pos (a*t)]
  · intro t
    rw [(ds q t).deriv]
    dsimp only [r]
    rarith [h.chord_sign (hu t) hq ((abs_neg _).trans hσ) * ha]
  · intro t
    by_cases ht : z t = p
    · rw [ht, sub_self, rad_zero]
      have hd : 0 < rad (p-q) := by rarith [hp.separated hq hσ]
      rarith [pow_pos hd 2]
    · have hne := rad_pos_iff.mpr (sub_ne_zero.mpr ht)
      exact add_pos_of_pos_of_nonneg (mul_pos (exp_pos _) (pow_pos hne 2)) (sq_nonneg _)

/-! ## Application to angular flow -/

open Geometry.Sheet Bichar

variable {g : Met} {h : Sheet}

structure Drift (g : Met) (h : Sheet) (a : ℝ) (e : V 3 → V 3) : Prop where
  pos : 0 < a
  small : Small e
  ode (s x t) :
    HasDerivAt (h.step g s x)
      (a • (aim (h.step g s x t) + e (h.step g s x t))) t
  valid : h.Valid g

lemma diameter (hx : rad x = 1) (hy : rad y = 1) : rad (x-y) ≤ 2 :=
  (rad_sub_le x y).trans (by rarith [hx, hy])

namespace Drift
variable [RayAPI] (d : Drift g h a e)
include d

lemma tangent (x : V 3) (hx : rad x = 1) : x ⬝ᵥ (aim x + e x) = 0 := by
  have hd := diffSq (d.ode 0 x 0)
  simp only [rad_step, d.valid.raw.step_self, angle_eq hx, dotProduct_smul, smul_eq_mul] at hd
  have hz := hd.unique (hasDerivAt_const ..)
  rw [mul_eq_zero_iff_left (by rarith), mul_eq_zero_iff_left d.pos.ne'] at hz
  exact hz

variable (hp : Pole e σ p) (hq : Pole e (-σ) q) (hσ : |σ| = 1)
include hp hq hσ

lemma est (hx : rad x = 1) {s t : ℝ} (ht : 0 ≤ σ * (t-s)) :
    rad (h.step g s x t - p) * rad (x-q) ≤
      exp (-(a * (σ * (t-s))) / 2) * rad (x-p) * 2 := by
  let z (u : ℝ) := h.step g s x (s + σ * u)
  have dz (u) : HasDerivAt z ((σ*a) • (aim (z u) + e (z u))) u := by
    have hd := (d.ode s x _).scomp u (((hasDerivAt_id' u).const_mul σ).const_add s)
    rw [mul_one, smul_smul] at hd
    exact hd
  have he := d.small.compare d.pos hp hq hσ z (fun _ => rad_step ..) dz ht
  dsimp only [z] at he
  rw [show s + σ*(σ*(t-s)) = t by rarith [sign_sq hσ * (t-s)],
    mul_zero, add_zero, d.valid.raw.step_self, angle_eq hx] at he
  apply (sq_le_sq₀ (mul_nonneg (rad_nonneg _) (rad_nonneg _))
    (mul_nonneg (mul_nonneg (exp_pos _).le (rad_nonneg _)) (by rarith))).mp
  rw [mul_pow, mul_pow, mul_pow, ← exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by rarith : (2 : ℝ) ≠ 0), exp_neg,
    mul_assoc _ _ (2^2), ← div_eq_inv_mul, le_div_iff₀ (exp_pos _), mul_comm, ← mul_assoc]
  apply he.trans (mul_le_mul_of_nonneg_left _ (sq_nonneg _))
  exact pow_le_pow_left₀ (rad_nonneg _) (diameter (rad_step ..) hq.unit) _

/-- Actual time evolution fixes our equilibrium. Use the comparison estimate to
see this in one direction, and invert. -/
lemma orbit : h.Orbit g (fun _ => p) where
  rad _ := hp.unit
  step s t := by
    have forward (s t : ℝ) (ht : 0 ≤ σ * (t-s)) : h.step g s p t = p := by
      have he := d.est hp hq hσ hp.unit ht
      rw [sub_self, rad_zero, mul_zero, zero_mul] at he
      have hpos : 0 < rad (p-q) := by rarith [hp.separated hq hσ]
      by_contra hn
      exact (mul_pos (rad_pos_iff.mpr (sub_ne_zero.mpr hn)) hpos).not_ge he
    rcases le_total 0 (σ * (t-s)) with ht | ht
    · exact forward s t ht
    · have hv := d.valid.raw.step_inv t hp.unit s
      rwa [forward t s (by rarith [ht])] at hv

/-- Exponential decay of the step Jacobian at the equilibrium, by the comparison
estimate extended to nearby chord perturbations. -/
lemma est_jac {s t : ℝ} (ht : 0 ≤ σ * (t-s)) :
    h.b g s p t ≤ exp (-(a * (σ * (t-s))) / 2) * 8 := by
  apply (d.valid.raw.diff_step s hp.unit t).hasFDerivAt.le_of_lip' (by positivity)
  have pne : p ≠ 0 := rad_pos_iff.mp (by rarith [hp.unit])
  have hc : ContinuousAt (fun x => rad (dir x - q)) p :=
    continuous_rad.continuousAt.comp
      ((differentiableAt_dir pne).continuousAt.sub continuousAt_const)
  have hlt : 1 < rad (dir p - q) := by
    rw [dir_eq hp.unit]; rarith [hp.separated hq hσ]
  filter_upwards [hc.eventually (lt_mem_nhds hlt), eventually_ne_nhds pne] with x hsep hx
  have he := d.est hp hq hσ (rad_dir hx) ht
  rw [(d.orbit hp hq hσ).step, ← d.valid.canonical.step g s x, angle_eq_dir hx]
  apply (norm_le_rad _).trans ((le_mul_of_one_le_right (rad_nonneg _) hsep.le).trans (he.trans _))
  have hb := dir_bound p hx
  rw [hp.unit, one_mul, dir_eq hp.unit, rad_sub_comm p, rad_sub_comm p] at hb
  have hd : rad (dir x - p) ≤ 4 * ‖x-p‖ := by rarith [hb, rad3 (x-p)]
  rarith [hd * exp_pos (-(a * (σ * (t-s))) / 2)]

omit [RayAPI] hp hq hσ in
lemma late (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ u, T ≤ u → 0 ≤ u ∧ exp (-(a*u) / 2) * C ≤ ε := by
  have hu : Tendsto (fun u => -(a*u) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop d.pos)).atBot_div_const
      (by rarith)
  have hv := (tendsto_exp_atBot.comp hu).mul_const C
  rw [zero_mul] at hv
  exact eventually_atTop.mp ((eventually_ge_atTop 0).and
    (hv.eventually (ge_mem_nhds hε)))

lemma attracts : h.Attractor g σ (fun _ => p) :=
  ⟨d.orbit hp hq hσ, fun _ hε => by
    obtain ⟨T, hT⟩ := d.late 8 hε
    refine ⟨T, fun s t ht => ?_⟩
    obtain ⟨ht', hb⟩ := hT _ ht
    exact (d.est_jac hp hq hσ ht').trans hb⟩

lemma basin (s : ℝ) (hx : rad x = 1) (hne : x ≠ q) : h.Basin g σ (fun _ => p) s x := by
  intro ε hε
  have hpos := rad_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨T, hT⟩ := d.late (rad (x-p) * 2) (mul_pos hε hpos)
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨ht', hb⟩ := hT _ ht
  rw [dist_eq_norm]
  apply (norm_le_rad _).trans
  apply (mul_le_mul_iff_of_pos_right hpos).mp ((d.est hp hq hσ hx ht').trans _)
  rwa [mul_assoc]

end Drift

/-- With any small C¹ error on the target wind, and any positive scaling,
we get constant north and south poles with north–south estimates. -/
public theorem chords [RayAPI] (hv : h.Valid g) (ha : 0 < a)
    (herr : ∀ x, rad x = 1 → DifferentiableAt ℝ (fun z => e (dir z)) x ∧
      jnorm 1 (fun z => e (dir z)) x ≤ 1/1000)
    (ode : ∀ s x t, HasDerivAt (h.step g s x)
      (a • (aim (h.step g s x t) + e (h.step g s x t))) t) :
    ∃ n s, h.NS g (-1) (fun _ => n) (fun _ => s) := by
  have d : Drift g h a e := ⟨ha, ⟨herr⟩, ode, hv⟩
  have hN : |(1 : ℝ)| = 1 := abs_one
  have hS : |(-1 : ℝ)| = 1 := (abs_neg _).trans hN
  obtain ⟨p, hp⟩ := d.small.exists_pole hN d.tangent
  obtain ⟨q, hq⟩ := d.small.exists_pole hS d.tangent
  have hp' : Pole e (- -1) p := by rwa [neg_neg]
  refine ⟨p, q, ?_, d.attracts hq hp' hS, ?_, ?_, fun _ _ => d.basin hq hp' hS _⟩
  · rw [neg_neg]; exact d.attracts hp hq hN
  · intro t
    exact sub_ne_zero.mp (rad_pos_iff.mp (by rarith [hp.separated hq hN]))
  · intro s x
    rw [neg_neg]
    exact d.basin hp hq hN s

end

/-!
# Angular wind variation

We differentiate the null tangency identities for the lifted sheet. Similar to
`Sphere.Steer.Graph`, but simpler triangular calculation here: no tuning of
the surface gravity reading, and we allow the radial displacement to be a function
of angle (important in arranging nontrivial reads on both sides).
-/

section

open Bichar Geometry Geometry.Sheet Cyl _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology _root_.ContDiff

sb_fix_matrix

@[expose] public section

def G (g : Fabric) (b : Bool) : Met := gi (face b g)

def T : V 4 := tx 1 0

def wing (w : V 3) : V 4 := tx 0 ((0.1 : ℝ) • w)

/-- Normalizations and nondegeneracy needed from spherical geometry. -/
structure Crown (g : Fabric) (b : Bool) (x : V 3) : Prop where
  slope_ne : slope g b x ≠ 0
  scale_ne : scale g b x ≠ 0
  mixed (w : V 3) : bil (G g b (pt 0.1 x)) T (tx 0 w) = -scale g b x * (x ⬝ᵥ w)
  cross {w : V 3} : x ⬝ᵥ w = 0 → ∀ᶠ r in 𝓝 (0.1 : ℝ), bil (G g b (pt r x)) T (wing w) = 0
  angular {v w : V 3} : x ⬝ᵥ v = 0 → x ⬝ᵥ w = 0 →
    bil (G g b (pt 0.1 x)) (wing v) (wing w) = scale g b x * (v ⬝ᵥ w)

def path (g h : Fabric) (b : Bool) (t : ℝ) : Met := G g b + t • G h b

def round : Sheet := Sheet.sphere 0.1 1

lemma path_base (g h : Fabric) (b : Bool) : path g h b 0 = G g b := by
  rw [path, zero_smul, add_zero]

structure Sweeps (g h : Fabric) (b : Bool) (f : ℝ → Sheet) : Prop where
  crown (x : V 3) : rad x = 1 → Crown g b x
  d_g : Differentiable ℝ (G g b)
  d_h : Differentiable ℝ (G h b)
  base : f 0 = round
  still (x : V 3) : rad x = 1 → round.wind (G g b) x = 0
  css : ∀ᶠ t in 𝓝 0, (f t).CSS (path g h b t)
  smooth (x : V 3) : rad x = 1 →
    ContDiffAt ℝ 2 (fun z : ℝ × V 3 => (f z.1).r 0 z.2) (0, x)
  d_wind (x : V 3) : rad x = 1 →
    DifferentiableAt ℝ (fun t => Sheet.wind (f t) (path g h b t) x) 0

def proj (x v : V 3) := v - (x ⬝ᵥ v) • x

lemma bil_TT (A : Mat 4 4) : bil A T T = A 0 0 := by
  rw [T, tx_single_zero, bil_single]

lemma bil_T (A : Mat 4 4) (v : V 3) : bil A T (tx 0 v) = sp (A 0) ⬝ᵥ v := by
  rw [T, tx_single_zero, bil_single_left]
  change A 0 ⬝ᵥ tx 0 v = _
  rw [dotProduct, Fin.sum_univ_succ, tx_zero, mul_zero, zero_add]
  rfl

lemma proj_tan {x : V 3} (hx : rad x = 1) (v) : x ⬝ᵥ proj x v = 0 := by
  rw [proj, dotProduct_sub, dotProduct_smul, rad_eq_one.mp hx, smul_eq_mul, mul_one, sub_self]

lemma proj_eq {x v : V 3} (h : x ⬝ᵥ v = 0) : proj x v = v := by
  rw [proj, h, zero_smul, sub_zero]

lemma proj_dot {x v w : V 3} (h : x ⬝ᵥ w = 0) : w ⬝ᵥ proj x v = w ⬝ᵥ v := by
  rw [proj, dotProduct_sub, dotProduct_smul, dotProduct_comm w x, h, smul_zero, sub_zero]

lemma wing_drag {g : Fabric} (h : Fabric) {b : Bool} {x : V 3}
    (hne : scale g b x ≠ 0) (v : V 3) :
    bil (G h b (pt 0.1 x)) T (wing (proj x v)) = scale g b x * (drag g h b x ⬝ᵥ v) := by
  rw [wing, bil_T, G, proj, drag]
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul, smul_dotProduct, sub_dotProduct]
  rw [← mul_assoc (scale g b x), mul_div_cancel₀ _ hne]
  rarith

end

/-! ## Differentiating angular tangents -/

lemma mixed (r : ℝ → V 3 → ℝ) (x : V 3)
    (hr : ContDiffAt ℝ 2 (Function.uncurry r) (0, x)) :
    HasDerivAt (fun t => fderiv ℝ (r t) x)
      (fderiv ℝ (fun y => deriv (fun t => r t y) 0) x) 0 := by
  let w (t : ℝ) (y : V 3) := deriv (fun u => r u y) t
  have h₁ : ContDiffAt ℝ 2 (fun p : (ℝ × V 3) × ℝ => r p.2 p.1.2) ((0, x), 0) :=
    hr.comp ((0, x), 0) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have hw : ContDiffAt ℝ 1 (Function.uncurry w) (0, x) :=
    (ContDiffAt.fderiv (m := 1) (f := fun p : ℝ × V 3 => fun t => r t p.2)
      (g := Prod.fst) h₁ contDiffAt_fst (by decide)).clm_apply contDiffAt_const
  have h₂ : ContDiffAt ℝ 1 (fun p : (ℝ × V 3) × V 3 => w p.1.1 p.2) ((0, x), x) :=
    hw.comp ((0, x), x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  apply mixed_deriv (f := Function.uncurry r) (g := Function.uncurry w)
    (A := fun p => fderiv ℝ (w p.1) p.2)
  · filter_upwards [hr.eventually (by decide), hw.eventually (by decide)] with ⟨t, y⟩ ht hw
    exact ⟨((ht.comp (f := fun s => (s, y)) t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by decide)).hasDerivAt, ((hw.comp y
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)).hasFDerivAt⟩
  · exact (ContDiffAt.fderiv (m := 0) (f := fun p : ℝ × V 3 => w p.1)
      (g := Prod.snd) h₂ contDiffAt_snd (by decide)).continuousAt
  · filter_upwards [((continuousAt_id (x := (0 : ℝ))).prodMk
      continuousAt_const).eventually (hr.eventually (by decide))] with t ht
    exact ((ht.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by decide)).hasFDerivAt

def lift (f : Sheet) (x v : V 3) : V 3 := (fderiv ℝ (f.phase 0) x v).1

lemma lift_eq {f : Sheet} {x : V 3} (hf : f.Reg 2) (hx : rad x = 1) (v) :
    lift f x v = f.r 0 x • proj x v + fderiv ℝ (f.r 0) x v • x := by
  have hs := ((hf 0 hx).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    (by decide)
  have h₁ : DifferentiableAt ℝ (f.r 0) x := hs.fst
  have h₂ : DifferentiableAt ℝ (f.p 0) x := hs.snd
  have ne := rad_pos_iff.mp (by rarith [hx] : 0 < rad x)
  have ha := (contDiffAt_angle (k := 1) ne).differentiableAt (by decide)
  have hd := (h₁.hasFDerivAt.smul ha.hasFDerivAt).prodMk h₂.hasFDerivAt
  change HasFDerivAt (f.phase 0) _ x at hd
  rw [lift, hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_angle ne, angle_eq hx, hx, inv_one, one_smul]
  rfl

namespace Sweeps
variable {g h : Fabric} {b : Bool} {f : ℝ → Sheet} {x : V 3}
    (s : Sweeps g h b f) (hx : rad x = 1)
include s hx

local notation "R" => fun t => Sheet.r (f t) 0 x
local notation "R'" => deriv (fun t => Sheet.r (f t) 0 x) 0
local notation "D" => fderiv ℝ (fun y => deriv (fun t => Sheet.r (f t) 0 y) 0) x
local notation "W" => fun t => Sheet.wind (f t) (path g h b t) x
local notation "W'" => deriv (fun t => Sheet.wind (f t) (path g h b t) x) 0

omit hx in
lemma r_base : (f 0).r 0 = (fun _ => 0.1) := by rw [s.base]; rfl

lemma d_r : HasDerivAt R R' 0 :=
  (((s.smooth x hx).comp (f := fun t => (t, x)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).hasDerivAt

lemma w_zero : (f 0).wind (path g h b 0) x = 0 := by
  rw [s.base, path_base, s.still x hx]

omit hx in
lemma dr_zero : fderiv ℝ ((f 0).r 0) x = 0 := by
  rw [s.r_base, fderiv_fun_const]; rfl

lemma lift_zero (v) : lift (f 0) x v = (0.1 : ℝ) • proj x v := by
  rw [lift_eq s.css.self_of_nhds.valid.reg hx, s.dr_zero, s.r_base,
    zero_apply, zero_smul, add_zero]

lemma d_test (v) : HasDerivAt (fun t => tx 0 (lift (f t) x v))
    (tx 0 (R' • proj x v + D v • x)) 0 := by
  apply (hasDerivAt_const ..).tx
  have hm := (mixed (fun t => (f t).r 0) x (s.smooth x hx)).clm_apply (hasDerivAt_const 0 v)
  rw [map_zero, add_zero] at hm
  exact (((s.d_r hx).smul_const (proj x v)).add (hm.smul_const x)).congr_of_eventuallyEq
    (s.css.mono (fun _ hc => lift_eq hc.valid.reg hx v))

local notation "K" => fun t => generator (f t) (path g h b t) x

lemma k_zero : generator (f 0) (path g h b 0) x = T := by
  rw [generator, s.w_zero hx, map_zero]
  rfl

section
variable [CSSAPI]

lemma dw_tan : x ⬝ᵥ W' = 0 := by
  have hd := (hasDerivAt_const 0 x).dotProduct (s.d_wind x hx).hasDerivAt
  rw [zero_dotProduct, zero_add] at hd
  exact hd.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq
    (s.css.mono (fun _ hc => hc.laws.tang hx)))

lemma d_k : HasDerivAt K (wing W') 0 := by
  have hw := (s.d_wind x hx).hasDerivAt
  have hm := (mixed (fun t => (f t).r 0) x (s.smooth x hx)).clm_apply hw
  have hd := ((s.d_r hx).smul hw).add (hm.smul_const x)
  rw [s.w_zero hx, smul_zero, add_zero, map_zero, s.dr_zero, zero_apply, add_zero,
    zero_smul, add_zero, s.r_base] at hd
  change HasDerivAt (fun t => tx 1 (lift (f t) x ((W) t))) (tx 0 _) 0
  apply (hasDerivAt_const ..).tx
  apply hd.congr_of_eventuallyEq
  filter_upwards [s.css] with t hc
  rw [lift_eq hc.valid.reg hx, proj_eq (hc.laws.tang hx)]
  rfl

end

/-! ## Metric on the graph -/

local notation "A" => fun r => G g b (pt r x)
local notation "B" => fun r => G h b (pt r x)
local notation "P" => fun t => path g h b t (Sheet.pt (f t) 0 x)

omit hx in
lemma d_rad : Differentiable ℝ A ∧ Differentiable ℝ B := by
  have hd : Differentiable ℝ (fun r => pt r x) :=
    (differentiable_const _).tx ((differentiable_id (𝕜 := ℝ) (E := ℝ)).smul (differentiable_const x))
  exact ⟨s.d_g.comp hd, s.d_h.comp hd⟩

omit s in
lemma p_path : P = fun t => (A) ((R) t) + t • (B) ((R) t) := by
  funext t
  rw [Sheet.pt, phase_fst, angle_eq hx]
  rfl

lemma p_zero : path g h b 0 ((f 0).pt 0 x) = G g b (pt 0.1 x) := by
  rw [path_base, Sheet.pt, phase_fst, angle_eq hx, s.r_base]
  rfl

local notation "Ã" => deriv (fun r => G g b (pt r x)) 0.1
local notation "M" => R' • Ã + G h b (pt 0.1 x)

lemma d_p : HasDerivAt P M 0 := by
  have ha := ((s.d_rad (x := x)).1 _).hasDerivAt.scomp 0 (s.d_r hx)
  have hb := ((s.d_rad (x := x)).2 _).hasDerivAt.scomp 0 (s.d_r hx)
  have hd := ha.add ((hasDerivAt_id' 0).smul hb)
  rw [zero_smul, one_smul, zero_add, Function.comp_apply, s.r_base] at hd
  rw [p_path hx]
  exact hd

omit hx in
lemma bil_rad (w : V 4) :
    HasDerivAt (fun r => bil (G g b (pt r x)) T w) (bil Ã T w) 0.1 := by
  have hd := ((s.d_rad (x := x)).1 0.1).hasDerivAt.bil (hasDerivAt_const _ T)
    (hasDerivAt_const _ w)
  rwa [bil_zero_left, bil_zero_right, add_zero, add_zero] at hd

omit hx in
lemma ttk : bil Ã T T = slope g b x := by
  have hd := s.bil_rad (x := x) T
  simp only [bil_TT] at hd
  rw [bil_TT]
  exact hd.deriv.symm

lemma tk (v : V 3) :
    bil M T (wing (proj x v)) = scale g b x * (drag g h b x ⬝ᵥ v) := by
  have c := s.crown x hx
  have hd := (s.bil_rad (x := x) (wing (proj x v))).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (c.cross (proj_tan hx v)))
  rw [add_bil, smul_bil, hd, mul_zero, zero_add, wing_drag h c.scale_ne]

variable [CSSAPI]

/-- The null identity reads off radial displacement. -/
lemma moves : R' = displacement g h b x := by
  have c := s.crown x hx
  have he := ((s.d_p hx).bil (s.d_k hx) (s.d_k hx)).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (s.css.mono fun _ hc => hc.laws.null hx))
  have hsymm : (G g b (pt 0.1 x)).IsSymm := back_symm ..
  rw [s.k_zero hx, s.p_zero hx, hsymm.bil_comm (wing _),
    (c.cross (s.dw_tan hx)).self_of_nhds, add_zero, add_zero, add_bil,
    smul_bil, s.ttk, bil_TT] at he
  rw [displacement, ← G, eq_div_iff c.slope_ne]
  rarith [he]

public lemma d_moves : HasDerivAt R (displacement g h b x) 0 := by
  rw [← s.moves hx]; exact s.d_r hx

lemma grad_eq (i : Fin 3) : grad (displacement g h b) x i = D (Pi.single i 1) := by
  have he : (fun y => deriv (fun t => (f t).r 0 y) 0) =ᶠ[𝓝 x]
      (fun y => displacement g h b (dir y)) := by
    filter_upwards [eventually_ne_nhds (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))] with y hy
    rw [← s.moves (rad_dir hy)]
    apply EventuallyEq.deriv_eq
    filter_upwards [s.css] with t hc
    rw [← angle_eq_dir hy]
    exact congrArg Prod.fst (hc.valid.canonical 0 y).symm
  rw [he.fderiv_eq]
  rfl

lemma dw_dot (v : V 3) : W' ⬝ᵥ v = D v - drag g h b x ⬝ᵥ v := by
  have c := s.crown x hx
  have he := ((s.d_p hx).bil (s.d_k hx) (s.d_test hx v)).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (s.css.mono fun _ hc => hc.laws.orth hx v))
  rw [s.k_zero hx, s.p_zero hx, s.lift_zero hx, ← wing, s.tk hx,
    c.angular (s.dw_tan hx) (proj_tan hx v), proj_dot (s.dw_tan hx),
    c.mixed, dotProduct_add, dotProduct_smul, dotProduct_smul, proj_tan hx v, smul_zero, zero_add,
    rad_eq_one.mp hx, smul_eq_mul, mul_one] at he
  apply mul_left_cancel₀ c.scale_ne
  rarith [he]

/-- And angular orthogonality reads off wind. -/
public lemma drift :
    deriv (fun t => (f t).wind (path g h b t) x) 0 = read g h b x := by
  funext i
  rw [read, Pi.sub_apply, s.grad_eq hx]
  simpa using s.dw_dot hx (Pi.single i 1)

end Sweeps

end

/-!
# Spinning up both chambers

Along a spoke in a nearby station's metric probe direction, wind over amplitude
converges in C¹ to the model readout. This suffices for north–south, by chord
comparison. We need the spoke not just at the model but at each nearby station,
to obtain an exact factor of amplitude however small.
-/

open Bichar Geometry Geometry.Sheet Cyl Ultra _root_.Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology _root_.ContDiff
sb_fix_matrix

@[expose] public section

structure Still (g : Fabric) (b : Bool) : Prop where
  crown (x : V 3) : rad x = 1 → Crown g b x
  css : round.CSS (G g b)
  strict : round.Strict (G g b) (-1) 5
  zero (x : V 3) : rad x = 1 → round.wind (G g b) x = 0

/-- Station hypotheses on one side. -/
structure Turns (g h : Fabric) (b : Bool) (f k : Hy Fabric) : Prop where
  base : Still g b
  probe : SteadyMetric (G h b)
  nearby : Ev (Still f b ∧ SteadyMetric (G k b))
  tf (z : V 4) : TendsCAt 5 uf (fun _ => G f b) (G g b) z
  tk (z : V 4) : TendsCAt 5 uf (fun _ => G k b) (G h b) z

end

@[expose] public def cloud (g : Met) := round.persist g

def breeze (g : Met) := (cloud g).wind g

lemma Still.cloud_base {g : Fabric} {b : Bool} (s : Still g b) (h : Fabric) :
    cloud (path g h b 0) = round := by rw [path_base]; exact s.css.valid.persist

lemma Still.breeze_base {g : Fabric} {b : Bool} (s : Still g b) (h : Fabric) (x : V 3) :
    breeze (path g h b 0) x = 0 := by
  rw [breeze, s.cloud_base, path_base]
  have he := s.zero (angle x) (rad_angle _)
  simpa only [wind, Sheet.pt, s.css.valid.canonical.phase, Sheet.p, s.css.valid.canonical 0 x] using he

lemma aim_smooth (x : V 3) : ContDiffAt ℝ 1 aim x := by
  have hi : ContDiffAt ℝ 1 id x := contDiffAt_id
  exact contDiffAt_const.sub ((contDiffAt_pi.mp hi 0).smul hi)

lemma symm (g h : Fabric) (b : Bool) (t : ℝ) (z : V 4) : (path g h b t z).IsSymm :=
  (back_symm ..).add ((back_symm ..).smul t)

lemma steady {g h : Fabric} {b : Bool} (s : Still g b) (k : SteadyMetric (G h b)) (t : ℝ) :
    SteadyMetric (path g h b t) := by
  intro u
  change Bichar.shift u (G g b) + t • Bichar.shift u (G h b) = _
  rw [s.css.steady, k]; rfl

lemma cloud_css [RayAPI] {g : Met} {δ : ℝ} (hg : SteadyMetric g)
    (h : round.Success g 2 1 (-1) δ) : (cloud g).CSS g := by
  refine ⟨h.valid, hg, fun t => h.unique ?_ ?_⟩
  · have he := h.valid.shift t
    rwa [hg] at he
  · exact fun u x => h.close (u+t) x

namespace Turns

variable {g h : Fabric} {b : Bool} {f k : Hy Fabric} (d : Turns g h b f k)
include d
local notation "P" => path g h b

lemma t_path (u : ℝ) (z : V 4) : TendsCAt 5 uf
    (fun _ y => path f k b y.1 y.2) (fun y => P y.1 y.2) (u, z) :=
  (d.tf z).snd'.add (tendsCAt_fst.smul (d.tk z).snd')

variable [ParameterAPI] [RayAPI]

lemma persistence :
    (∀ᶠ t in 𝓝 0, (cloud (P t)).CSS (P t)) ∧
    (∀ᶠ p in uf ×ˢ 𝓝 0, (cloud (path (@f p.1) (@k p.1) b p.2)).CSS
      (path (@f p.1) (@k p.1) b p.2)) ∧
    (∀ x : V 3, rad x = 1 → TendsCAt 2 uf
      (fun _ z => (cloud (path f k b z.1)).state z.2)
      (fun z => (cloud (P z.1)).state z.2) (0, 0, x)) := by
  have hc : round.CSS (P 0) := by rw [path_base]; exact d.base.css
  have hs : round.Strict (P 0) (-1) 5 := by rw [path_base]; exact d.base.strict
  have hm (s) (x) (_ : rad x = 1) :
      ∀ᶠ z in 𝓝 (0, round.pt s x),
        FamilyMatchAt 2 P (path f k b) z := by
    have ht := (d.t_path 0 (round.pt s x)).contDiffAt.continuousAt
    filter_upwards [ht.tendsto.eventually_sliced
      (hc.valid.lives s x s).start.1.sliced (.of_forall fun _ => symm ..)] with ⟨t, y⟩ hy
    exact ⟨d.t_path t y, hy, (d.t_path t y).tendsto.eventually_sliced hy
      (.of_forall fun _ => symm ..)⟩
  have ev : ∀ᶠ p in uf ×ˢ 𝓝 0, SteadyMetric (path (@f p.1) (@k p.1) b p.2) := by
    filter_upwards [tendsto_fst.eventually d.nearby] with p hp using steady hp.1 hp.2 _
  obtain ⟨δ, _, u, v, w⟩ := ParameterAPI.family (k := 2) le_rfl (by norm_num : |(-1:ℝ)| = 1)
    hc.valid (hc.periodic zero_lt_one) hs (.of_forall fun _ => steady d.base d.probe _ _)
    (ev.mono fun _ h => h _) hm
  exact ⟨u.mono fun _ => cloud_css (steady d.base d.probe _),
    (ev.and v).mono fun _ h => cloud_css h.1 h.2, w.self_of_nhds 0⟩

variable {x : V 3}

lemma t_state (hx : rad x = 1) :
    TendsCAt 2 uf (fun _ z => (cloud (path f k b z.1)).state (0, z.2))
      (fun z => (cloud (P z.1)).state (0, z.2)) (0, x) :=
  ((tendsCAt_fst (p := ((0:ℝ), x))).prodMk ((tendsCAt_fixed (c := (0:ℝ))).prodMk
    tendsCAt_snd)).andThen (d.persistence.2.2 x hx)

lemma t_breeze (hx : rad x = 1) : TendsCAt 2 uf
    (fun _ z => breeze (path f k b z.1) z.2)
    (fun z => breeze (P z.1) z.2) (0, x) := by
  let po (A : ℝ → Met) (z : ℝ × V 3) := ((cloud (A z.1)).phase 0 z.2).1
  have hp : TendsCAt 2 uf (fun _ => po (path f k b)) (po P) (0, x) :=
    (d.t_state hx).fst.smul ((tendsCAt_snd (p := ((0:ℝ), x))).post
      (contDiffAt_angle (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))))
  have hj := hp.post (g := tx 0) (contDiffAt_const.tx contDiffAt_id)
  have hm := (tendsCAt_fst.prodMk hj).andThen
    ((d.t_path 0 _).of_le (by decide))
  have hv := d.persistence.1.self_of_nhds.valid
  have ha : ContDiffAt ℝ 2 (fderiv ℝ angle) (po P (0, x)) :=
    (contDiffAt_angle (hv.phase_ne 0 x)).fderiv_right le_rfl
  exact (hp.post ha).clm_apply ((hm.prodMk (d.t_state hx).snd).post
    (cd_vel (hv.lives 0 x 0).start.1.sliced (hv.p_ne 0 x)))

public lemma sweeps : Sweeps g h b (fun t => cloud (P t)) where
  crown := d.base.crown
  d_g z := (d.tf z).contDiffAt.differentiableAt (by decide)
  d_h z := (d.tk z).contDiffAt.differentiableAt (by decide)
  base := d.base.cloud_base h
  still := d.base.zero
  css := d.persistence.1
  smooth _ hx := (d.t_state hx).contDiffAt.fst
  d_wind x hx := ((d.t_breeze hx).contDiffAt.comp (f := fun t => (t, x)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)

variable [CSSAPI]

lemma partial_breeze (hx : rad x = 1) :
    fderiv ℝ (fun z : ℝ × V 3 => breeze (P z.1) z.2) (0, x) (1, 0) = read g h b x :=
  (((d.t_breeze hx).contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t, x)) 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))).deriv.symm.trans (d.sweeps.drift hx)

variable {u : Hy ℝ} (tu : Tendsto (@u) uf (𝓝 0)) (pos : Ev (0 < u))
include tu pos

/-- Joint horizon persistence in a parameter family gives C² convergence of the
wind families near perturbation amplitude zero; hence C¹ convergence of secants
from zero amplitude even as the amplitude goes to zero. As both model and nearby
stations have wind at zero amplitude exactly zero, the secants reduce to division,
while their limit is the model amplitude derivative: the angular read. -/
lemma secant (hx : rad x = 1) :
    TendsCAt 1 uf
      (fun _ y => u⁻¹ • breeze (path f k b u) (dir y) - aim (dir y))
      (fun y => read g h b (dir y) - aim (dir y)) x := by
  have ne := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  have hd : TendsCAt 1 uf (fun _ => dir) dir x := (contDiffAt_dir ne).tendsCAt
  have ht₀ := (tendsCAt_fixed (c := (0:ℝ))).prodMk hd
  have ht₁ := (tendsCAt_const tu).prodMk hd
  have hv : TendsCAt 1 uf (fun _ y => u⁻¹ • ((u, dir y) - (0, dir y))) (fun _ => (1, 0)) x := by
    apply (tendsCAt_fixed (c := (1, 0))).congr _ .rfl
    filter_upwards [tendsto_fst.eventually pos] with ⟨i, y⟩ hi
    change (1, 0) = (@u i)⁻¹ • ((@u i, dir y) - (0, dir y))
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.smul_mk, smul_zero, smul_eq_mul,
      inv_mul_cancel₀ hi.ne']
  have he := ht₀.smul_sub_post ht₁ hv (d.t_breeze (rad_dir ne)) (by decide) (by decide)
  have ha := aim_smooth (dir x)
  refine TendsCAt.sub ?_ (hd.post ha)
  apply he.congr
  · filter_upwards [tendsto_fst.eventually d.nearby] with ⟨i, y⟩ hi
    dsimp only
    rw [hi.1.breeze_base, sub_zero]
  · filter_upwards [eventually_ne_nhds ne] with y hy
    exact d.partial_breeze (rad_dir hy)

end Turns

lemma jet_eq (f : V 3 → V 3) (x) : jnorm 1 f x = max ‖f x‖ ‖fderiv ℝ f x‖ :=
  (jnorm_succ' (k := 0)).trans (by rw [jnorm_zero])

lemma jet_limit {v : Hy (V 3 → V 3)} {w : V 3 → V 3} {x}
    (ht : TendsCAt 1 uf (@v) w x) :
    Tendsto (fun p : UIdx × V 3 => jnorm 1 (@v p.1) p.2)
      (uf ×ˢ 𝓝 x) (𝓝 (jnorm 1 w x)) := by
  simp only [jet_eq]
  exact ht.tendsto.norm.max (ht.tendsto_fderiv le_rfl).norm

/-- Uniformize strict jet bounds. -/
lemma small_ev {v : Hy (V 3 → V 3)} {w : V 3 → V 3} {ε : ℝ}
    (ht : ∀ x, rad x = 1 → TendsCAt 1 uf (@v) w x)
    (hb : ∀ x, rad x = 1 → jnorm 1 w x < ε) :
    Ev (∀ x, rad x = 1 → DifferentiableAt ℝ v x ∧ jnorm 1 v x < ε) :=
  (isCompact_rad_eq 1).eventually_all (fun x hx =>
    ((ht x hx).eventually_differentiableAt le_rfl).and
      ((jet_limit (ht x hx)).eventually (gt_mem_nhds (hb x hx))))

lemma cloud_short {g : Met} (hc : (cloud g).CSS g)
    (hr : ∀ x, rad x = 1 → (cloud g).r 0 x < 0.139) (t : ℝ) (x) :
    (cloud g).r t x < 0.139 := by
  rw [← zero_add t, Sheet.r, ← shift_state, hc.static, ← hc.valid.canonical 0 x]
  exact hr _ (rad_angle _)

/-- Perturbative creation of north and south poles. The scale
of the actual perturbation need only be positive and small; the
geometric inputs require strict estimates at the *model* station only. -/
public theorem Turns.ns [ParameterAPI] [RayAPI] [CSSAPI]
    {g h : Fabric} {b : Bool} {f k : Hy Fabric} {u : Hy ℝ}
    (d : Turns g h b f k) (hr : GoodRead g h)
    (tu : Tendsto (@u) uf (𝓝 0)) (pos : Ev (0 < u)) :
    Ev (∃ F : Sheet, F.Valid (path f k b u) ∧ (∀ t x, F.r t x < 0.139) ∧
      ∃ n s, F.NS (path f k b u) (-1) (fun _ => n) (fun _ => s)) := by
  have short : Ev (∀ x, rad x = 1 → (cloud (path f k b u)).r 0 x < 0.139) := by
    refine (isCompact_rad_eq 1).eventually_all fun x hx => ?_
    have ht := ((tendsCAt_const tu).prodMk (tendsCAt_id (x := x))).andThen
      (d.t_state hx)
    apply ht.fst.tendsto.eventually (gt_mem_nhds _)
    rw [d.base.cloud_base]
    change (0.1 : ℝ) < _; norm_num
  filter_upwards [pos, (tendsto_id.prodMk tu).eventually d.persistence.2.1, short,
    small_ev (fun _ hx => d.secant tu pos hx) (hr b)] with i hi hc hr e
  change 0 < u at hi
  change (cloud (path f k b u)).CSS (path f k b u) at hc
  let E (x : V 3) := u⁻¹ • breeze (path f k b u) x - aim x
  refine ⟨_, hc.valid, cloud_short hc hr, chords (e := E) hc.valid hi ?_ ?_⟩
  · exact fun x hx => ⟨(e x hx).1, (e x hx).2.le.trans (by norm_num)⟩
  · intro s x t
    unfold E
    rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hi.ne', one_smul]
    exact hc.laws.step_deriv _ _ _

/-! ## Openness and convexity of good feedback -/

def row (A : Mat 4 4) := sp (A 0)

section
variable {g h : Fabric} {f k : Hy Fabric} {b : Bool}
    (tg : ∀ z, TendsCAt 3 uf (fun _ => G f b) (G g b) z)
    (th : ∀ z, TendsCAt 3 uf (fun _ => G k b) (G h b) z)

include tg

lemma slope_limit (x) :
    TendsCAt 2 uf (fun _ => slope f b) (slope g b) x := by
  let a : ℝ × V 3 := (0.1, x)
  have hp : ContDiffAt ℝ 3 (fun z => pt z.1 z.2) a :=
    contDiffAt_const.tx (contDiffAt_fst.smul contDiffAt_snd)
  have ht := (((hp.tendsCAt.andThen (tg _)).apply 0).apply 0).fderiv1 (m := 2) (by decide)
  exact ((tendsCAt_fixed.prodMk tendsCAt_id).andThen ht).clm_apply tendsCAt_fixed

lemma eval_limit (x) : TendsCAt 2 uf
    (fun _ y => G f b (pt 0.1 y)) (fun y => G g b (pt 0.1 y)) x := by
  have hp : ContDiffAt ℝ 3 (pt 0.1) x :=
    contDiffAt_const.tx ((contDiffAt_const (c := (0.1:ℝ))).smul contDiffAt_id)
  exact (hp.tendsCAt.andThen (tg _)).of_le (by decide)

lemma row_limit (x) : TendsCAt 2 uf
    (fun _ y => row (G f b (pt 0.1 y))) (fun y => row (G g b (pt 0.1 y))) x :=
  ((eval_limit tg x).apply 0).post (g := sp) (contDiffAt_id.sp)

lemma scale_limit (x) :
    TendsCAt 2 uf (fun _ => scale f b) (scale g b) x :=
  (((row_limit tg x).prodMk tendsCAt_id).post
    (g := fun z => z.1 ⬝ᵥ z.2) (contDiffAt_fst.dotProduct contDiffAt_snd)).neg

include th
variable {x : V 3} (c : Crown g b x)
include c

lemma drag_limit : TendsCAt 2 uf (fun _ => drag f k b) (drag g h b) x := by
  have hv := row_limit th x
  have hp := (hv.prodMk tendsCAt_id).post
    (g := fun z => z.1 ⬝ᵥ z.2) (contDiffAt_fst.dotProduct contDiffAt_snd)
  exact ((tendsCAt_fixed (c := (0.1 : ℝ))).div (scale_limit tg x) c.scale_ne).smul
    (hv.sub (hp.smul tendsCAt_id))

variable (hx : rad x = 1)
include hx

lemma ds_limit : TendsCAt 2 uf
    (fun _ y => displacement f k b (dir y)) (fun y => displacement g h b (dir y)) x := by
  apply (contDiffAt_dir (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).tendsCAt.andThen
    (g := fun i => displacement (@f i) (@k i) b) (g₀ := displacement g h b)
  rw [dir_eq hx]
  exact ((eval_limit th x).apply 0 |>.apply 0).neg.div (slope_limit tg x) c.slope_ne

lemma read_limit : TendsCAt 1 uf (fun _ => read f k b) (read g h b) x := by
  have hd := ds_limit tg th c hx
  have hg : TendsCAt 1 uf
      (fun _ => grad (displacement f k b)) (grad (displacement g h b)) x :=
    TendsCAt.pi (fun i => (hd.fderiv_right (by decide)).clm_apply
      (tendsCAt_fixed (c := Pi.single i 1)))
  exact hg.sub ((drag_limit tg th c).of_le (by decide))

lemma error_limit : TendsCAt 1 uf
    (fun _ y => read f k b (dir y) - aim (dir y))
    (fun y => read g h b (dir y) - aim (dir y)) x := by
  have ht : TendsCAt 1 uf (fun _ => dir) dir x :=
    (contDiffAt_dir (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).tendsCAt
  refine TendsCAt.sub (ht.andThen (g := fun i => read (@f i) (@k i) b) (g₀ := read g h b) ?_)
    (ht.post (aim_smooth _))
  rw [dir_eq hx]
  exact read_limit tg th c hx

end

variable {g h : Fabric}

public lemma GoodRead.ev {f k : Hy Fabric} (hr : GoodRead g h)
    (c : ∀ b x, rad x = 1 → Crown g b x)
    (tg : ∀ b z, TendsCAt 3 uf (fun _ => G f b) (G g b) z)
    (th : ∀ b z, TendsCAt 3 uf (fun _ => G k b) (G h b) z) :
    Ev (GoodRead f k) := by
  apply eventually_all.mpr
  intro b
  filter_upwards [small_ev (fun x hx => error_limit (tg b) (th b) (c b x hx) hx) (hr b)]
    with i hi using fun x hx => (hi x hx).2

public lemma GoodRead.exact_aim (he : ∀ b x, rad x = 1 → read g h b x = aim x) :
    GoodRead g h := by
  intro b x hx
  have he' : (fun y => read g h b (dir y) - aim (dir y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [eventually_ne_nhds (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))] with y hy
    exact sub_eq_zero.mpr (he _ _ (rad_dir hy))
  rw [jnorm_congr he', jet_eq]
  norm_num

public lemma Crown.displacement_cd {b : Bool} {x : V 3} (c : Crown g b x)
    (hg : ContDiff ℝ 3 (G g b)) (hh : ContDiff ℝ 3 (G h b)) (hx : rad x = 1) :
    ContDiffAt ℝ 2 (fun y => displacement g h b (dir y)) x :=
  (ds_limit (f := g) (k := h) (fun _ => hg.contDiffAt.tendsCAt)
    (fun _ => hh.contDiffAt.tendsCAt) c hx).contDiffAt

lemma error_cd {b : Bool} {x : V 3} (c : Crown g b x)
    (hg : ContDiff ℝ 3 (G g b)) (hh : ContDiff ℝ 3 (G h b)) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun y => read g h b (dir y) - aim (dir y)) x :=
  (error_limit (f := g) (k := h) (fun _ => hg.contDiffAt.tendsCAt)
    (fun _ => hh.contDiffAt.tendsCAt) c hx).contDiffAt

variable {k l : Fabric} {r s : ℝ}

public lemma read_mix {b : Bool} {x : V 3} (c : Crown g b x)
    (hg : ContDiff ℝ 3 (G g b)) (hh : ContDiff ℝ 3 (G h b))
    (hk : ContDiff ℝ 3 (G k b)) (hx : rad x = 1)
    (hl : G l b = r • G h b + s • G k b) :
    read g l b x = r • read g h b x + s • read g k b x := by
  let d (m : Fabric) (y : V 3) := displacement g m b (dir y)
  unfold G at hl
  have eq : d l = r • d h + s • d k := by
    funext y
    simp only [d, displacement, hl, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [neg_add, add_div, ← mul_div_assoc, ← mul_div_assoc, mul_neg, mul_neg]
  have df := (c.displacement_cd hg hh hx).differentiableAt (by decide)
  have dk := (c.displacement_cd hg hk hx).differentiableAt (by decide)
  have hd := (df.hasFDerivAt.const_smul r).add (dk.hasFDerivAt.const_smul s)
  change HasFDerivAt (r • d h + s • d k) _ x at hd
  rw [← eq] at hd
  have dr : drag g l b x = r • drag g h b x + s • drag g k b x := by
    let v (m : Fabric) := sp (gi (face b m) (pt 0.1 x) 0)
    have hv : v l = r • v h + s • v k := by dsimp only [v]; rw [hl]; rfl
    change _ • (v l - (v l ⬝ᵥ x) • x) = _
    rw [hv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      add_smul, mul_smul, mul_smul, add_sub_add_comm, ← smul_sub, ← smul_sub, smul_add,
      smul_comm _ r, smul_comm _ s]
    rfl
  have gr : grad (displacement g l b) x =
      r • grad (displacement g h b) x + s • grad (displacement g k b) x := by
    funext i; change fderiv ℝ (d l) x _ = _; rw [hd.fderiv]; rfl
  rw [read, gr, dr, add_sub_add_comm, ← smul_sub, ← smul_sub]
  rfl

public lemma GoodRead.mix (fh : GoodRead g h) (fk : GoodRead g k)
    (c : ∀ b x, rad x = 1 → Crown g b x)
    (hg : ∀ b, ContDiff ℝ 3 (G g b)) (hh : ∀ b, ContDiff ℝ 3 (G h b))
    (hk : ∀ b, ContDiff ℝ 3 (G k b))
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1)
    (hl : ∀ b, G l b = r • G h b + s • G k b) :
    GoodRead g l := by
  intro b x hx
  let w (z : Fabric) := fun y => read g z b (dir y) - aim (dir y)
  have he : w l =ᶠ[𝓝 x] r • w h + s • w k := by
    filter_upwards [eventually_ne_nhds (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))] with y hy
    simp only [w, read_mix (c _ _ (rad_dir hy)) (hg b) (hh b) (hk b) (rad_dir hy) (hl b),
      Pi.add_apply, Pi.smul_apply]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrs, one_smul]
  change jnorm 1 (w l) x < _
  have dh : ContDiffAt ℝ (↑(1:ℕ)) (w h) x := error_cd (c _ _ hx) (hg b) (hh b) hx
  have dk : ContDiffAt ℝ (↑(1:ℕ)) (w k) x := error_cd (c _ _ hx) (hg b) (hk b) hx
  rw [jnorm_congr he]
  apply lt_of_le_of_lt (jnorm_add (dh.const_smul r) (dk.const_smul s))
  change jnorm 1 (r • w h) x + jnorm 1 (s • w k) x < _
  rw [jnorm_const_smul r dh, jnorm_const_smul s dk, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
  exact convex_Iio _ (show jnorm 1 (w h) x ∈ Set.Iio 0.0001 from fh b x hx)
    (show jnorm 1 (w k) x ∈ Set.Iio 0.0001 from fk b x hx) hr hs hrs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye
