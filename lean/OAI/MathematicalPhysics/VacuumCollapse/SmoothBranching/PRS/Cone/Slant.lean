module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterSlant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial.CenterBlock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ.WDZRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Slanted weights on families

Proof of SlantAPI.

* Rewrite in log costs; show scale invariance.
* Single-metric escape lemma; handle two basic cases (stationary,
  and sufficiently large permanent slope).
* A certificate condition, with an iteration for uniform bounds on
  accumulated cost. There is a variant when we only get certificates
  on the exterior scales (both ends).
* Finite time stability (including lifting null vectors), using the
  C^k convergence calculus.
* Produce certificates from profiles by finite time stability.
  Uniform and exterior arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slant

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Radial growth and rates

First part of SlantAPI proof. Along outgoing rays we have linear
escape to the right on the cylinder. This is robust in a small
tolerance for the outgoing test, and after one unit of time we are
strictly outgoing. Also, rays transform simply under dyadic
rescaling. We package the Slant condition logarithmically, as an
upper bound on cost of traversing any ray.

Two ways to meet it: use a sufficiently steep weight, or have the
estimate already unweighted.
-/

section

open Render Cyl Set Filter Render.WDZ Real Damping Micro
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "P" => V 4 × V 4
local notation "D₀" => Set.prod X X
variable {g : Tensor} {Ω : Weight} {k : ℕ}
variable {σ T a c C s b : ℝ} {z : ℝ → P}

structure Ray (g : Tensor) (σ : ℝ) (z : ℝ → P) (T : ℝ) : Prop where
  abs : |σ| = 1
  time : 0 ≤ T
  dom : ∀ t ∈ Icc 0 T, z t ∈ D₀
  ode : ∀ t ∈ Icc 0 T, HasDerivAt z (σ • hamVF (pcar g) (z t)) t
  start : pcar g (z 0) = 0

namespace Ray

variable (h : Ray g σ z T)
include h

lemma zero : 0 ∈ Icc 0 T := left_mem_Icc.mpr h.time
lemma last : T ∈ Icc 0 T := right_mem_Icc.mpr h.time
lemma here : z 0 ∈ D₀ := h.dom _ h.zero
lemma there : z T ∈ D₀ := h.dom _ h.last

lemma shorten (ha : a ∈ Icc 0 T) : Ray g σ z a :=
  ⟨h.abs, ha.1,
    fun t ht => h.dom t ⟨ht.1, ht.2.trans ha.2⟩,
    fun t ht => h.ode t ⟨ht.1, ht.2.trans ha.2⟩, h.start⟩

lemma null (hg : Road g) (t) (ht : t ∈ Icc 0 T) : pcar g (z t) = 0 :=
  (hg.conserved (convex_Icc ..) h.dom
    (fun t ht => (h.ode t ht).hasDerivWithinAt) ht h.zero).trans h.start

lemma shift (hg : Road g) (ha : a ∈ Icc 0 T) :
    Ray g σ (fun t => z (a+t)) (T-a) := by
  have mem (t) (ht : t ∈ Icc 0 (T-a)) : a+t ∈ Icc 0 T :=
    ⟨add_nonneg ha.1 ht.1, le_sub_iff_add_le'.mp ht.2⟩
  refine ⟨h.abs, sub_nonneg.mpr ha.2, fun t ht => h.dom _ (mem t ht),
    fun t ht => ?_, by simpa using h.null hg _ ha⟩
  simpa only [one_smul] using! (h.ode _ (mem t ht)).scomp t ((hasDerivAt_id' t).const_add a)

lemma clock (t) (ht : t ∈ Icc (0 : ℝ) 1) : T*t ∈ Icc 0 T :=
  ⟨mul_nonneg h.time ht.1, mul_le_of_le_one_right h.time ht.2⟩

lemma resize (t) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x => z (T*x)) ((T*σ) • hamVF (pcar g) (z (T*t))) t := by
  simpa only [mul_one, smul_smul] using!
    (h.ode _ (h.clock t ht)).scomp t ((hasDerivAt_id' t).const_mul T)

end Ray

def lo (x : P) : ℝ := log (rad x.1)

def hi (x : P) : ℝ := log (rad x.2)

def tol (g : Tensor) (σ : ℝ) (x : P) : ℝ :=
  σ * x.1 0 * velocity g x 0 / (rad x.1 * rad x.2)

/-- Log amplitude transfer potential. -/
def price (Ω : Weight) (s : ℝ) (x : P) : ℝ :=
  -lo x + (s+1/2)*(lo x + hi x) - Ω.log (lo x)

def cost (Ω : Weight) (c s : ℝ) (z : ℝ → P) (T : ℝ) : ℝ :=
  price Ω s (z T) - price Ω s (z 0) + c*T

def Rate (k : ℕ) (g : Tensor) (Ω : Weight) (c C : ℝ) : Prop :=
  ∀ σ z T, Ray g σ z T → -c ≤ tol g σ (z 0) →
  ∀ s ∈ Icc 0 (k : ℝ), cost Ω c s z T ≤ C

lemma cost_mono (h : b ≤ c) (hT : 0 ≤ T) :
    cost Ω b s z T ≤ cost Ω c s z T :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h hT)

private lemma wd_price (Ω : Weight) {x y : P} (hx : x ∈ D₀) (hy : y ∈ D₀)
    (hC : 0 < C) :
    rad x.1 / rad y.1 *
      (rad y.1 * rad y.2 / (rad x.1 * rad x.2)) ^ (s + 1/2) *
      (Ω x.1 / Ω y.1) ≤ C * exp (-c*T) ↔
    price Ω s y - price Ω s x + c*T ≤ log C := by
  have hx1 := rad_pos_iff.mpr hx.1
  have hx2 := rad_pos_iff.mpr hx.2
  have hy1 := rad_pos_iff.mpr hy.1
  have hy2 := rad_pos_iff.mpr hy.2
  rw [Ω.val_of_ne hx.1, Ω.val_of_ne hy.1, ← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul, log_div, log_rpow, log_exp]
  unfold price lo hi
  constructor <;> intro h <;> linarith only [h]

private lemma sign_abs {t : ℝ} (h : t ≠ 0) : |sign t| = 1 := by
  rcases sign_apply_eq_of_ne_zero _ h with h | h <;> simp [h]

private lemma tol_test {x : P} (hx : x ∈ D₀) :
    a ≤ tol g σ x ↔ a * rad x.1 * rad x.2 ≤ σ * x.1 0 * velocity g x 0 := by
  rw [tol, mul_assoc a, le_div_iff₀ (mul_pos (rad_pos_iff.mpr hx.1) (rad_pos_iff.mpr hx.2))]

theorem Rate.bound (h : Rate k g Ω c C) :
    WDZ.HamiltonBound Ω.val c (exp (max C 0)) k g := by
  intro t z hx hd hp hw s hs
  have hx₀ := hx _ (left_mem_Icc.mpr zero_le_one)
  have hx₁ := hx _ (right_mem_Icc.mpr zero_le_one)
  rw [wd_price _ hx₀ hx₁ (exp_pos _), log_exp]
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul] at hd
    have e := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) (C := 0) (fun _ _ => by simp)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at e
    simpa only [e, sub_self, abs_zero, mul_zero, add_zero] using le_max_right C 0
  have ht' := abs_pos.mpr ht
  have mem (τ) (hτ : τ ∈ Icc 0 |t|) : τ/|t| ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hτ.1 ht'.le, (div_le_one ht').mpr hτ.2⟩
  have hr : Ray g (sign t) (fun τ => z (τ/|t|)) |t| := by
    refine ⟨sign_abs ht, ht'.le, fun τ hτ => hx _ (mem τ hτ), fun τ hτ => ?_, by simpa⟩
    have he : 1/|t| * t = sign t := by
      rcases lt_or_gt_of_ne ht with h | h
      · rw [abs_of_neg h, sign_of_neg h]; field_simp
      · rw [abs_of_pos h, sign_of_pos h]; field_simp
    simpa only [smul_smul, he] using!
      (hd _ (mem τ hτ)).scomp τ ((hasDerivAt_id' τ).div_const |t|)
  have hh := h _ _ _ hr (by rw [zero_div, tol_test hx₀]; exact hw) s hs
  rw [cost, div_self ht'.ne', zero_div] at hh
  exact hh.trans (le_max_left ..)

theorem Rate.slant (h : Rate k g Ω c C) (hc : 0 < c) : Slant k Ω g :=
  ⟨c, hc, _, exp_pos _, h.bound⟩

theorem rate (h : Slant k Ω g) :
    ∃ c > 0, ∃ C, Rate k g Ω c C := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  refine ⟨c, hc, max (log C) 0, fun σ z T hr ho s hs => ?_⟩
  rcases hr.time.eq_or_lt with e | ht
  · subst T
    simp [cost]
  have he : sign (T*σ) = σ := by
    rcases (abs_eq zero_le_one).mp hr.abs with rfl | rfl <;>
      simp [Real.sign_neg, sign_of_pos ht]
  have hh := h _ _ (fun t ht => hr.dom _ (hr.clock t ht)) hr.resize
    (by rw [mul_zero]; exact hr.start)
    (by rw [mul_zero, he]; exact (tol_test hr.here).mp ho) s hs

  rw [mul_zero, mul_one, abs_mul, abs_of_pos ht, hr.abs, mul_one,
    wd_price _ hr.here hr.there hC] at hh
  exact hh.trans (le_max_left ..)

/-! ### Change of scale -/

def zoom (a b : ℝ) (x : P) : P := (a • x.1, b • x.2)

structure Scale (a b : ℝ) (g : Tensor) (Ω : Weight) (g' : Tensor) (Ω' : Weight) : Prop where
  apos : 0 < a
  bpos : 0 < b
  met_eq (x) : met g' (a • x) = met g x
  log_eq (t) : Ω'.log (log a + t) = Ω.log t

namespace Scale

lemma backward (g : Tensor) (hp : Ω.Proper) (i : ℤ) :
    Scale (2 ^ i) 1 (scroll i g) (Ω.roll i) g Ω :=
  ⟨by positivity, one_pos, fun _ => rfl,
    fun _ => by rw [← exp_shift, log_exp, Weight.roll, hp.slide_log]⟩

lemma forward (g : Tensor) (hp : Ω.Proper) (i : ℤ) (hb : 0 < b) :
    Scale (2 ^ (-i)) b g Ω (scroll i g) (Ω.roll i) := by
  refine ⟨by positivity, hb, fun x => ?_, fun t => ?_⟩
  · change met g (dy i (dy (-i) x)) = _
    rw [← dy_add, add_neg_cancel, dy_zero]
  · rw [← exp_shift, log_exp, Weight.roll, hp.slide_log, shift_neg, add_neg_cancel_left]

variable {g' : Tensor} {Ω' : Weight} (h : Scale a b g Ω g' Ω')
include h

lemma p (x) : pcar g' (zoom a b x) = (a*b) * pcar g x := by
  simp only [pcar, zoom, h.met_eq, bil_smul_smul, rad_smul, abs_of_pos h.apos, abs_of_pos h.bpos]
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  have := h.bpos
  field_simp

private def cle : (V 4 × V 4) ≃L[ℝ] (V 4 × V 4) :=
  (Units.mk0 a h.apos.ne' • ContinuousLinearEquiv.refl ℝ (V 4)).prodCongr
    (Units.mk0 b h.bpos.ne' • ContinuousLinearEquiv.refl ℝ (V 4))

lemma ham (x) : hamVF (pcar g') (zoom a b x) = zoom a b (hamVF (pcar g) x) := by
  have hc : pcar g' ∘ h.cle = (a*b) • pcar g := funext h.p
  have hd (v) : fderiv ℝ (pcar g') (zoom a b x) (zoom a b v) =
      (a*b) * fderiv ℝ (pcar g) x v := by
    have hh := h.cle.comp_right_fderiv (f := pcar g') (x := x)
    rw [hc, fderiv_const_smul_field] at hh
    exact DFunLike.congr_fun hh.symm v
  ext i
  · let v : P := (0, Pi.single i 1)
    change _ = a * fderiv ℝ (pcar g) x v
    have hv : zoom a b v = b • v := by simp [v, zoom]
    have hh := hd v
    rw [hv, map_smul, smul_eq_mul, mul_comm a, mul_assoc] at hh
    exact mul_left_cancel₀ h.bpos.ne' hh
  · let v : P := (Pi.single i 1, 0)
    change -_ = b * -fderiv ℝ (pcar g) x v
    have hv : zoom a b v = a • v := by simp [v, zoom]
    have hh := hd v
    rw [hv, map_smul, smul_eq_mul, mul_assoc] at hh
    rw [mul_neg]
    exact congrArg Neg.neg (mul_left_cancel₀ h.apos.ne' hh)

lemma ray (hr : Ray g σ z T) : Ray g' σ (fun t => zoom a b (z t)) T := by
  refine ⟨hr.abs, hr.time,
    fun t ht => ⟨smul_ne_zero h.apos.ne' (hr.dom t ht).1, smul_ne_zero h.bpos.ne' (hr.dom t ht).2⟩,
    fun t ht => ?_, by rw [h.p, hr.start, mul_zero]⟩
  have hd := h.cle.hasFDerivAt.comp_hasDerivAt t (hr.ode t ht)
  rw [map_smul] at hd
  rw [h.ham]
  exact hd

lemma tolerance (σ x) : tol g' σ (zoom a b x) = tol g σ x := by
  have ha := h.apos
  have hb := h.bpos
  simp only [tol, velocity, zoom, h.met_eq, Matrix.mulVec_smul, rad_smul, abs_of_pos ha,
    abs_of_pos hb, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  field_simp

variable {x : P}

lemma low (hx : x ∈ D₀) : lo (zoom a b x) = log a + lo x := by
  simp only [lo, zoom, rad_smul, abs_of_pos h.apos,
    log_mul h.apos.ne' (rad_pos_iff.mpr hx.1).ne']

lemma high (hx : x ∈ D₀) : hi (zoom a b x) = log b + hi x := by
  simp only [hi, zoom, rad_smul, abs_of_pos h.bpos,
    log_mul h.bpos.ne' (rad_pos_iff.mpr hx.2).ne']

lemma cost_eq (hr : Ray g σ z T) :
    cost Ω' c s (fun t => zoom a b (z t)) T = cost Ω c s z T := by
  simp only [cost, price, h.low hr.here, h.low hr.there, h.high hr.here, h.high hr.there, h.log_eq]
  ring

end Scale

theorem Rate.roll (hp : Ω.Proper) (h : Rate k g Ω c C) (i : ℤ) :
    Rate k (scroll i g) (Ω.roll i) c C := by
  have he := Scale.backward g hp i
  intro σ z T hr ho s hs
  rw [← he.cost_eq hr]
  exact h _ _ _ (he.ray hr) (by rw [he.tolerance]; exact ho) s hs

theorem roll (hp : Ω.Proper) (h : Slant k Ω g) (i : ℤ) :
    Slant k (Ω.roll i) (scroll i g) := by
  obtain ⟨c, hc, C, h⟩ := h.rate
  exact (h.roll hp i).slant hc

/-! #### Radial growth -/

lemma motion (hg : Road g) :
    ∃ K ≥ 0, ∀ σ z T, Ray g σ z T →
      |lo (z T) - lo (z 0)| ≤ K*T ∧ |hi (z T) - hi (z 0)| ≤ K*T := by
  obtain ⟨K, hK, h⟩ := hg.bounds
  refine ⟨K, hK, fun σ z T hr => ?_⟩
  have he : K*T = K*|T-0| := by rw [sub_zero, abs_of_nonneg hr.time]
  rw [he]
  refine ⟨Road.log_motion (convex_Icc ..) (fun t ht => (hr.dom t ht).1)
    (fun t ht => (hr.ode t ht).hasDerivWithinAt.fst) (fun t ht => ?_) hr.zero hr.last,
    Road.log_motion (convex_Icc ..) (fun t ht => (hr.dom t ht).2)
    (fun t ht => (hr.ode t ht).hasDerivWithinAt.snd) (fun t ht => ?_) hr.zero hr.last⟩
  · rw [Prod.smul_fst, rad_smul, hr.abs, one_mul]
    exact (h _ (hr.dom t ht) (hr.null hg t ht)).1
  · rw [Prod.smul_snd, rad_smul, hr.abs, one_mul]
    exact (h _ (hr.dom t ht) (hr.null hg t ht)).2

private lemma coordinate (hg : Road g) :
    ∃ m > 0, ∀ σ z T, Ray g σ z T →
      ∃ q v : ℝ → ℝ, ∀ t ∈ Icc 0 T,
        m ≤ v t ∧ q t ≤ rad (z t).1 ∧
        tol g σ (z t) * rad (z t).1 = q t * v t ∧
        HasDerivAt q (2 * rad (z t).1 * v t) t := by
  obtain ⟨m, hm, _, _, h⟩ := hg.speed_bounds
  refine ⟨m, hm, fun σ z T hr => ?_⟩
  let d := sign (velocity g (z 0) 0)
  have hd : |d| = 1 := sign_abs (hg.time_ne hr.here hr.start)
  have dd : d * d = 1 := by rw [← sq, ← sq_abs, hd, one_pow]
  have ss : σ * σ = 1 := by rw [← sq, ← sq_abs, hr.abs, one_pow]
  refine ⟨fun t => d * σ * (z t).1 0, fun t => d * velocity g (z t) 0 / rad (z t).2,
    fun t ht => ?_⟩
  have hz := hr.dom t ht
  have hx := rad_pos_iff.mpr hz.1
  have hy := rad_pos_iff.mpr hz.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := hg.oriented isPreconnected_Icc hr.dom (hr.null hg)
      (fun t ht => (hr.ode t ht).continuousAt.continuousWithinAt)
      (d := d) hr.zero ht (sign_mul_nonneg _)
    rw [le_div_iff₀ hy, ← abs_of_nonneg hs, abs_mul, hd, one_mul]
    exact (h _ hz (hr.null hg t ht)).1
  · apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, hd, hr.abs, one_mul, one_mul]
    exact (norm_le_pi_norm _ _).trans (norm_le_rad _)
  · unfold tol
    field_simp
    linear_combination - (σ * (z t).1 0 * velocity g (z t) 0) * dd
  · have hf : HasDerivAt (fun t => (z t).1) (σ • (hamVF (pcar g) (z t)).1) t :=
      (hr.ode t ht).fst
    have he := (hasDerivAt_pi.mp hf 0).const_mul (d*σ)
    rw [hg.fst hz (hr.null hg t ht), Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_assoc d σ (σ * _), ← mul_assoc σ, ss, one_mul] at he
    rw [show 2 * rad (z t).1 * (d * velocity g (z t) 0 / rad (z t).2) =
      d * (2 * (rad (z t).1 / rad (z t).2) * velocity g (z t) 0) by ring]
    exact he

private lemma launch {m δ : ℝ} {r q v : ℝ → ℝ} (hm : 0 < m) (ht : 1 ≤ T)
    (h : ∀ t ∈ Icc 0 T, 0 < r t ∧ m ≤ v t ∧ q t ≤ r t ∧
      HasDerivAt q (2 * r t * v t) t)
    (h₁ : ∀ t ∈ Icc 0 1, δ ≤ m * r t * exp (-m*t)) :
    δ + q 0 ≤ q T * exp (-m*T) := by
  let f t := q t * exp (-m*t)
  let f' t := (2 * r t * v t - m * q t) * exp (-m*t)
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt f (f' t) t := by
    have hh := (h t ht).2.2.2.mul (((hasDerivAt_id' t).const_mul (-m)).exp)
    rw [show f' t = 2*r t*v t*exp (-m*t) + q t * (exp (-m*t)*(-m*1)) by unfold f'; ring]
    exact hh
  have hl (t) (ht : t ∈ Icc 0 T) : m * r t * exp (-m*t) ≤ f' t := by
    obtain ⟨hr, hv, hq, _⟩ := h t ht
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left hq hm.le,
        mul_le_mul_of_nonneg_left hv hr.le]) (exp_pos _).le
  have hc : ContinuousOn f (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) hc
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have hr := (h t (interior_subset ht)).1
    exact le_trans (by positivity) (hl t (interior_subset ht))
  refine le_trans ?_ (hmono ⟨zero_le_one, ht⟩
    (right_mem_Icc.mpr (zero_le_one.trans ht)) ht)
  have hs := Icc_subset_Icc (le_refl 0) ht
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one (hc.mono hs)
    (fun t ht => hd t (hs (Ioo_subset_Icc_self ht)))
  have ht' := Ioo_subset_Icc_self ht
  have hh := (h₁ t ht').trans (hl t (hs ht'))
  rw [he, sub_zero, div_one, show f 0 = q 0 by simp [f]] at hh
  exact le_sub_iff_add_le.mp hh

/-- An outgoing ray (small tolerance) makes linear progress, up to
an additive error. Indeed there is a signed time coordinate q with
q' ≥ 2m·radius for some m > 0 metric-dependent. Thus q' - m q is
itself ≥ m·radius. Using that the radius cannot change too quickly,
over the first unit of time this forces a gain in exp(-mt)·q, then
the rest follows by monotonicity. The tolerance is chosen so that q
doesn't start too negative compared to this gain. -/
theorem escape (hg : Road g) :
    ∃ d > 0, ∃ m > 0, ∃ B ≥ 0, ∀ σ z T, Ray g σ z T →
      -d ≤ tol g σ (z 0) →
      m*T - B ≤ lo (z T) - lo (z 0) ∧ (1 ≤ T → 0 < tol g σ (z T)) := by
  obtain ⟨K, hK, hmotion⟩ := motion hg
  obtain ⟨m, hm, hq⟩ := coordinate hg
  let L := m * exp (-K) * exp (-m)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L/2*m, by positivity, m, hm, max (m+K) (-log (L/2)), by positivity,
    fun σ z T hr ho => ?_⟩
  rcases lt_or_ge T 1 with ht | ht
  · refine ⟨?_, fun ht' => (ht.not_ge ht').elim⟩
    apply le_trans _ (abs_le.mp (hmotion _ _ _ hr).1).1
    linarith only [le_max_left (m+K) (-log (L/2)), mul_le_of_le_one_right hm.le ht.le,
      mul_le_of_le_one_right hK ht.le]
  let r t := rad (z t).1
  have rp (t) (ht : t ∈ Icc 0 T) : 0 < r t := rad_pos_iff.mpr (hr.dom t ht).1
  have r₀ := rp _ hr.zero
  have rT := rp _ hr.last
  obtain ⟨q, v, h⟩ := hq _ _ _ hr
  have h₀ : -(L/2)*r 0 ≤ q 0 := by
    have hv := (h _ hr.zero).1
    apply le_of_mul_le_mul_right _ (hm.trans_le hv)
    rw [← (h _ hr.zero).2.2.1]
    apply le_trans _ (mul_le_mul_of_nonneg_right ho r₀.le)
    change _ ≤ -(L/2*m)*r 0
    rw [mul_right_comm, neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (mul_le_mul_of_nonneg_left hv (by positivity))) r₀.le
  have h₁ (t) (ht₁ : t ∈ Icc (0 : ℝ) 1) : L*r 0 ≤ m * r t * exp (-m*t) := by
    have ht' : t ∈ Icc 0 T := ⟨ht₁.1, ht₁.2.trans ht⟩
    have he : exp (-K)*r 0 ≤ r t := by
      rw [← log_le_log_iff (by positivity) (rp t ht'), log_mul (exp_pos _).ne' r₀.ne',
        log_exp, ← le_sub_iff_add_le]
      exact (neg_le_neg (mul_le_of_le_one_right hK ht₁.2)).trans
        (abs_le.mp (hmotion _ _ _ (hr.shorten ht')).1).1
    rw [show L*r 0 = m * (exp (-K)*r 0) * exp (-m) by unfold L; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left he hm.le)
      (exp_le_exp.mpr (by linarith only [mul_le_of_le_one_right hm.le ht₁.2]))
      (exp_pos _).le (mul_nonneg hm.le (rp t ht').le)
  have he : (L/2) * r 0 ≤ q T * exp (-m*T) :=
    le_trans (by linarith only [h₀]) (launch hm ht
      (fun t ht => ⟨rp t ht, (h t ht).1, (h t ht).2.1, (h t ht).2.2.2⟩) h₁)
  constructor
  · have he' : log ((L/2) * r 0) ≤ log (r T * exp (-m*T)) :=
      log_le_log (by positivity) (he.trans
        (mul_le_mul_of_nonneg_right (h _ hr.last).2.1 (exp_pos _).le))
    rw [log_mul (half_pos hL).ne' r₀.ne', log_mul rT.ne' (exp_pos _).ne', log_exp] at he'
    change _ ≤ log (r T) - log (r 0)
    linarith only [he', le_max_right (m+K) (-log (L/2))]
  · intro _
    have hp : 0 < q T :=
      pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) he) (exp_pos _).le
    refine pos_of_mul_pos_left ?_ (rad_pos_iff.mpr hr.there.1).le
    rw [(h _ hr.last).2.2.1]
    exact mul_pos hp (hm.trans_le (h _ hr.last).1)

lemma rough (hg : Road g) (hp : Ω.Proper) (k : ℕ) (c : ℝ) :
    ∃ A ≥ 0, ∀ σ z T, Ray g σ z T → ∀ s ∈ Icc 0 (k : ℝ),
      cost Ω c s z T ≤ A*T := by
  obtain ⟨K, hK, hm⟩ := motion hg
  obtain ⟨D, hD⟩ := hp.control 0
  let A := K + (k+1/2)*(K+K) + D*K + c
  refine ⟨max A 0, le_max_right .., fun σ z T hr s hs => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) hr.time)
  obtain ⟨h₁, h₂⟩ := hm _ _ _ hr
  have he := (hD.nonslip _ _).trans
    (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hD.one_le))
  have h₃ : (s+1/2)*((lo (z T)-lo (z 0))+(hi (z T)-hi (z 0))) ≤
      (k+1/2)*(K*T+K*T) := by
    have hT := hr.time
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.mp h₁).2 (abs_le.mp h₂).2)
      (add_nonneg hs.1 (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (add_le_add hs.2 le_rfl) (by positivity))
  unfold cost price A
  linarith only [h₃, (abs_le.mp h₁).1, (abs_le.mp he).1]

/-! ### Two quotable cases -/

theorem large (hg : Road g) (k : ℕ) :
    ∀ᶠ a in atTop, Slant k (Weight.ofPerm a) g := by
  obtain ⟨d, hd, m, hm, B, _, he⟩ := escape hg
  obtain ⟨A, _, hA⟩ := rough hg (Weight.proper_ofPerm le_rfl) k d
  filter_upwards [eventually_ge_atTop (A/m), eventually_ge_atTop 0] with a ha ha₀
  refine Rate.slant (C := a*B) (fun σ z T hr ho s hs => ?_) hd
  have h₁ := mul_le_mul_of_nonneg_left (he _ _ _ hr ho).1 ha₀
  have h₂ := (hA _ _ _ hr s hs).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp ha) hr.time)
  simp only [cost, price, Weight.log_ofPerm] at h₂ ⊢
  linarith only [h₁, h₂]

lemma add_weight (hg : Road g) (hp : Ω.Proper) (h : Slant k (Weight.ofPerm 0) g) :
    Slant k Ω g := by
  obtain ⟨d, hd, m, hm, B, hB, he⟩ := escape hg
  obtain ⟨a, ha, A, h⟩ := h.rate
  obtain ⟨D, hD⟩ := hp.control 0
  refine Rate.slant (C := A + D*B) (fun σ z T hr ho s hs => ?_) (lt_min hd ha)
  have h₁ := h _ _ _ hr ((neg_le_neg (min_le_right ..)).trans ho) s hs
  have h₂ := (he _ _ _ hr ((neg_le_neg (min_le_left ..)).trans ho)).1
  have h₃ : Ω.log (lo (z 0)) - Ω.log (lo (z T)) ≤ D*B := by
    have hl : lo (z 0) ≤ lo (z T) + B := by
      linarith only [h₂, mul_nonneg hm.le hr.time]
    have hh := hD.nonslip (lo (z T) + B) (lo (z T))
    rw [add_sub_cancel_left, abs_of_nonneg hB] at hh
    exact (sub_le_sub (hp.monotone_log hl) le_rfl).trans (abs_le.mp hh).2
  apply (cost_mono (min_le_right ..) hr.time).trans
  simp only [cost, price, Weight.log_ofPerm] at h₁ ⊢
  linarith only [h₁, h₃]

theorem stationary [HamAPI] {p : ℕ} (hp : 0 < p) (he : Echo p g) (hb : Dial.Cb 3 g)
    (hd : Damped k g) (hw : Ω.Proper) : Slant k Ω g := by
  have hb₂ : Dial.Cb 2 g := hb.lower (by decide)
  refine add_weight ⟨hb₂, Dial.robust_echo hp he (hb.lower (by decide)) hd.base.good⟩ hw ?_
  obtain ⟨c, C, hc, hC, h⟩ := hamilton_compact (k := k)
    ((cdGauge_valid _).compact_singleton hb₂)
    (fun _ hg => mem_singleton_iff.mp hg ▸ ⟨hd, p, hp, he⟩)
  specialize h g rfl 0
  rw [recenter_zero] at h
  refine ⟨c, hc, C, hC, fun t z hx hdz hs ho s hsk => ?_⟩
  simpa only [Weight.val_ofPerm_zero, Pi.one_apply, div_one, mul_one]
    using h t z hx hdz hs ho s hsk

/-! ### Finite certificates

Rather than prove upper bounds on cost via long trajectories or a
differential criterion, we use a block argument. The certificate
says: either you are done (cost ≤ C) or after a positive amount of
time you have paid nothing and are again outgoing. For handling
transitions between the ends and center, we also ask that radius has
increased.
-/

def Cut (g : Tensor) (Ω : Weight) (c C σ : ℝ) (z : ℝ → P) (T s : ℝ) : Prop :=
  cost Ω c s z T ≤ C ∨
    ∃ τ ∈ Icc 1 T, 0 ≤ tol g σ (z τ) ∧ lo (z 0) ≤ lo (z τ) ∧ cost Ω c s z τ ≤ 0

def base : Set (V 4 × V 4) :=
  {x | rad x ∈ Icc 1 2} ×ˢ {x | rad x = 1}

def Certificate (k : ℕ) (g : Tensor) (Ω : Weight) (c C : ℝ) : Prop :=
  ∀ σ z T s, z 0 ∈ base → Ray g σ z T → -c ≤ tol g σ (z 0) →
    s ∈ Icc 0 (k : ℝ) → Cut g Ω c C σ z T s

lemma Cut.mono {B : ℝ} (h : Cut g Ω c C σ z T s) (hT : 0 ≤ T) (hb : b ≤ c) (hB : C ≤ B) :
    Cut g Ω b B σ z T s := by
  rcases h with h | ⟨τ, hτ, ho, hl, h⟩
  · exact .inl ((cost_mono hb hT).trans (h.trans hB))
  · exact .inr ⟨τ, hτ, ho, hl, (cost_mono hb (zero_le_one.trans hτ.1)).trans h⟩

lemma Certificate.mono {B : ℝ} (h : Certificate k g Ω c C) (hb : b ≤ c) (hB : C ≤ B) :
    Certificate k g Ω b B :=
  fun σ z T s hx hr ho hs => (h σ z T s hx hr ((neg_le_neg hb).trans ho) hs).mono hr.time hb hB

lemma compact_base : IsCompact base := by
  refine IsCompact.prod ?_ (isCompact_rad_eq _)
  exact (isCompact_rad_le _).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ hx => hx.2)

lemma dom_base : base ⊆ D₀ :=
  fun _ hx => ⟨rad_pos_iff.mp (zero_lt_one.trans_le hx.1.1),
    rad_pos_iff.mp (zero_lt_one.trans_le hx.2.ge)⟩

private lemma normalize (hp : Ω.Proper) (hr : Ray g σ z T)
    (ho : -c ≤ tol g σ (z 0)) (hs : s ∈ Icc 0 (k : ℝ))
    (h : ∀ i : ℤ, lo (z 0) ∈ Icc (shift i) (shift i + log 2) →
      Certificate k (scroll i g) (Ω.roll i) c C) :
    Cut g Ω c C σ z T s := by
  have hx := rad_pos_iff.mpr hr.here.1
  have hy := rad_pos_iff.mpr hr.here.2
  obtain ⟨i, h₁, h₂⟩ := exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at h₂
  have hi : 0 < (2 : ℝ) ^ i := by positivity
  have hl : lo (z 0) ∈ Icc (shift i) (shift i + log 2) := by
    have ha := log_le_log hi h₁
    have hb := log_le_log hx h₂.le
    rw [log_mul hi.ne' (by norm_num), log_zpow] at hb
    rw [log_zpow] at ha
    exact ⟨ha, hb⟩
  let b := (rad (z 0).2)⁻¹
  have hb : 0 < b := inv_pos.mpr hy
  have he := Scale.forward g hp i hb
  have hx' : zoom (2 ^ (-i)) b (z 0) ∈ base := by
    constructor
    · change rad (((2 : ℝ)^(-i)) • (z 0).1) ∈ Icc 1 2
      rw [rad_smul, abs_of_pos he.apos, zpow_neg]
      exact ⟨(le_inv_mul_iff₀ hi).mpr (by simpa using h₁), (inv_mul_le_iff₀ hi).mpr h₂.le⟩
    · change rad (b • (z 0).2) = 1
      rw [rad_smul, abs_of_pos hb]
      exact inv_mul_cancel₀ hy.ne'
  rcases h i hl σ (fun t => zoom _ _ (z t)) T s hx' (he.ray hr)
      (by rw [he.tolerance]; exact ho) hs with h | ⟨τ, hτ, ho', hl', h⟩
  · rw [he.cost_eq hr] at h
    exact .inl h
  · have hr' := hr.shorten ⟨zero_le_one.trans hτ.1, hτ.2⟩
    rw [he.cost_eq hr'] at h
    rw [he.tolerance] at ho'
    rw [he.low hr.here, he.low hr'.there] at hl'
    exact .inr ⟨τ, hτ, ho', by linarith only [hl'], h⟩

/-- Iterate, allowing for a residual budget depending on current position. -/
private lemma iterate (hg : Road g) (hc : 0 ≤ c) (B : (V 4 × V 4) → ℝ)
    (hB : ∀ x, B x ≤ C)
    (h : ∀ σ z T s, Ray g σ z T → -c ≤ tol g σ (z 0) → s ∈ Icc 0 (k : ℝ) →
      cost Ω c s z T ≤ B (z 0) ∨
        ∃ τ ∈ Icc 1 T, 0 ≤ tol g σ (z τ) ∧ cost Ω c s z τ + B (z τ) ≤ B (z 0)) :
    Rate k g Ω c C := by
  intro σ z T hr ho s hs
  apply le_trans _ (hB (z 0))
  obtain ⟨n, hn⟩ := exists_nat_gt T
  induction n generalizing T z with
  | zero => rw [Nat.cast_zero] at hn; exact (hn.not_ge hr.time).elim
  | succ n ih =>
    rcases h σ z T s hr ho hs with h | ⟨τ, hτ, ho', h⟩
    · exact h
    have hn' : T - τ < n := by
      rw [Nat.cast_succ] at hn
      linarith only [hn, hτ.1]
    have he := ih _ _ (hr.shift hg ⟨zero_le_one.trans hτ.1, hτ.2⟩)
      (by rw [add_zero]; exact (neg_nonpos.mpr hc).trans ho') hn'
    rw [cost, add_zero, add_sub_cancel] at he
    unfold cost at h ⊢
    linarith only [he, h]

theorem of_certificate (hg : Road g) (hp : Ω.Proper) (hc : 0 ≤ c)
    (h : ∀ i : ℤ, Certificate k (scroll i g) (Ω.roll i) c C) :
    Rate k g Ω c C := by
  refine iterate hg hc (fun _ => C) (fun _ => le_rfl) (fun σ z T s hr ho hs => ?_)
  rcases normalize hp hr ho hs (fun i _ => h i) with h | ⟨τ, hτ, ho', _, h⟩
  · exact .inl h
  · exact .inr ⟨τ, hτ, ho', by linarith only [h]⟩

theorem of_exterior (hg : Road g) (hp : Ω.Proper) (hc : 0 < c) (hC : 0 ≤ C) (W : ℝ)
    (h : ∀ i : ℤ, W ≤ |shift i| → Certificate k (scroll i g) (Ω.roll i) c C) :
    Slant k Ω g := by
  obtain ⟨d, hd, m, hm, B, _, he⟩ := escape hg
  have hpv := lt_min hc hd
  obtain ⟨A, hA, hrgh⟩ := rough hg hp k (min c d)
  let R := W + log 2
  obtain ⟨L, hL, hL'⟩ := (eventually_ge_atTop (1 : ℝ) |>.and
    (eventually_ge_atTop ((2*R+B)/m))).exists
  have h0 := zero_le_one.trans hL
  let U := C + A*L
  have hU : C ≤ U := le_add_of_nonneg_right (mul_nonneg hA h0)
  let F (x : P) := if lo x < R then U else C
  have hF (x) : F x ∈ Icc C U := by
    unfold F
    split
    · exact ⟨hU, le_rfl⟩
    · exact ⟨le_rfl, hU⟩
  refine Rate.slant (iterate hg hpv.le F (fun x => (hF x).2)
    (fun σ z T s hr ho hs => ?_)) hpv
  rcases lt_or_ge |lo (z 0)| R with ha | ha
  · -- interior: pay at most A*L, then outside on right
    obtain ⟨ha, hb⟩ := abs_lt.mp ha
    have hf : F (z 0) = U := ite_eq_left hb
    rw [hf]
    rcases le_total T L with ht | ht
    · exact .inl ((hrgh _ _ _ hr _ hs).trans ((mul_le_mul_of_nonneg_left ht hA).trans
        (le_add_of_nonneg_left hC)))
    have hr' := hr.shorten ⟨h0, ht⟩
    obtain ⟨hgrow, hout⟩ := he _ _ _ hr' ((neg_le_neg (min_le_right ..)).trans ho)
    refine .inr ⟨L, ⟨hL, ht⟩, (hout hL).le, ?_⟩
    have hright : R ≤ lo (z L) := by
      linarith only [ha, hgrow, (div_le_iff₀ hm).mp hL']
    have hf' : F (z L) = C := ite_eq_right hright.not_gt
    rw [hf', add_comm]
    exact add_le_add le_rfl (hrgh _ _ _ hr' _ hs)
  · have hh (i) (hi : lo (z 0) ∈ Icc (shift i) (shift i + log 2)) : W ≤ |shift i| := by
      by_contra! hn
      obtain ⟨hl, hu⟩ := abs_lt.mp hn
      apply ha.not_gt
      dsimp only [R]
      exact abs_lt.mpr ⟨by linarith only [hl, hi.1, log_pos one_lt_two],
        by linarith only [hu, hi.2]⟩
    rcases normalize hp hr ho hs (fun i hi => (h i (hh i hi)).mono (min_le_left ..) le_rfl)
      with h | ⟨τ, hτ, ho', hl, h⟩
    · exact .inl (h.trans (hF _).1)
    refine .inr ⟨τ, hτ, ho', le_trans (add_le_of_nonpos_left h) ?_⟩
    unfold F
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact (h₂ (hl.trans_lt h₁)).elim
    · exact hU
    · exact le_rfl

end

section

open Render Cyl Set Filter Render.WDZ Real Damping Micro Ultra Dial EAlg
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "P" => V 4 × V 4
local notation "D₀" => Set.prod X X
variable {g : Hy Tensor} {Ω : Hy Weight} {G : Tensor} {W : Weight} {k : ℕ}

/-! ## Stability for finite times

The metric-weight pair at a standard window is the shadow of a
hyper-pair. Finite-time estimates pass to this shadow (and strict
versions transfer back). We're in a smooth ODE setting off the zero
section. The global Road conditions give actual rays for any desired
finite time; we use stability with finite horizons only. No uniform
estimates for long trajectories of nearby metrics needed here.
-/

structure Shadow (g : Hy Tensor) (Ω : Hy Weight) (G : Tensor) (W : Weight) : Prop where
  roads : Ev (Road g)
  road : Road G
  cg : TendsCOn 2 uf @g G X
  cw : TendsCOn 0 uf (fun i => (@Ω i).omega) W.omega X

variable {σ : ℝ} {z : Hy (ℝ → V 4 × V 4)} {t : Hy ℝ} {T : ℝ}
variable {x : Hy (V 4 × V 4)} {y : V 4 × V 4}

private abbrev field (G : Tensor) (σ : ℝ) (u : ℝ × V 4 × V 4) :=
  σ • hamVF (pcar G) u.2

private abbrev ivp (G : Tensor) (σ : ℝ) :=
  ode (univ ×ˢ D₀) (field G σ)

lemma good (h : Road G) (σ : ℝ) : (ivp G σ).Good :=
  ode_good_of_contDiffOn (isOpen_univ.prod (isOpen_X.prod isOpen_X)) fun u hu =>
    ((contDiffAt_const (c := σ)).smul ((h.field_cd hu.2).comp u contDiffAt_snd)).contDiffWithinAt

lemma Ray.follows {f : ℝ → P} (h : Ray G σ f T) (hg : Road G) :
    (ivp G σ).Lives 0 (f 0) T ∧ (ivp G σ).flowMap (0, f 0, T) = f T := by
  have hf : (ivp G σ).Sol f (Icc 0 T) :=
    fun u hu => ⟨⟨trivial, h.dom u hu⟩, (h.ode u hu).hasDerivWithinAt⟩
  exact ⟨(good hg σ).lives_of_sol isPreconnected_Icc hf h.zero h.last,
    (good hg σ).eq_of_sol isPreconnected_Icc hf h.zero h.last⟩

namespace Shadow
open SmoothBranching.Extensions

variable (h : Shadow g Ω G W)
include h

lemma tinv (hy : y ∈ D₀) :
    TendsCAt 2 uf (fun i (w : P) => (met (@g i) w.1)⁻¹) (fun w => (met G w.1)⁻¹) y :=
  ((tendsCAt_fst.andThen (h.cg _ hy.1)).clm mat).post
    (contDiffAt_id.matrix_inv (h.road.sliced hy.1).det_ne)

lemma tp (hy : y ∈ D₀) :
    TendsCAt 2 uf (fun i => pcar (@g i)) (pcar G) y := by
  let Q (p : Mat 4 4 × V 4) := bil p.1 p.2 p.2
  have hq (p) : ContDiffAt ℝ 2 Q p := contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd
  exact ((tendsCAt_fst.post (contDiffAt_rad hy.1)).mul
    (((h.tinv hy).prodMk tendsCAt_snd).post (hq _))).div
      (tendsCAt_snd.post (contDiffAt_rad hy.2)) (rad_pos_iff.mpr hy.2).ne'

lemma tvf (hy : y ∈ D₀) :
    TendsCAt 1 uf (fun i => hamVF (pcar (@g i))) (hamVF (pcar G)) y := by
  have hd := (h.tp hy).fderiv_right (m := 1) (by decide)
  exact (TendsCAt.pi fun _ => hd.clm_apply tendsCAt_fixed).prodMk
    (TendsCAt.pi fun _ => (hd.clm_apply tendsCAt_fixed).neg)

lemma endpoint {f : ℝ → P} (hf : Ray G σ f T) (hr : Ev (Ray g σ z t))
    (hz : Near (𝓝 (f 0)) (z 0)) (ht : Near (𝓝 T) t) :
    Near (𝓝 (f T)) (z t) := by
  have hg := good h.road σ
  obtain ⟨hl, he⟩ := hf.follows h.road
  have hm (u) (hu : u ∈ uIcc 0 T) : (ivp G σ).flow 0 (f 0) u ∈ D₀ :=
    (hg.finish (hg.uIcc_life hl hu)).2
  have hflow := (hg.tendsCAt_flowMap hl (h.roads.mono fun hg => good hg σ)
    (k := 1) le_rfl (by decide)
    (fun u hu => tendsto_snd.eventually
      ((isOpen_univ.prod (isOpen_X.prod isOpen_X)).mem_nhds ⟨trivial, hm u hu⟩))
    (fun u hu => (tendsCAt_fixed (c := σ)).smul (tendsCAt_snd.andThen (h.tvf (hm u hu))))).1
  rw [← he]
  refine (hflow.tendsto_apply (tendsto_const_nhds.prodMk_nhds
    (hz.tendsto.prodMk_nhds ht.tendsto))).congr' ?_
  filter_upwards [hr, h.roads] with i hr hg
  exact (hr.follows hg).2

lemma tolerance (hy : y ∈ D₀) (hx : Near (𝓝 y) x) (σ : ℝ) :
    Near (𝓝 (tol G σ y)) (tol g σ x) := by
  have hx := hx.tendsto
  have hv := ((h.tinv hy).tendsto_apply hx).matrix_mulVec hx.snd_nhds
  exact ((tendsto_const_nhds.mul (tendsto_pi_nhds.mp hx.fst_nhds 0)).mul
    (tendsto_pi_nhds.mp hv 0)).div
      (((continuous_rad.tendsto _).comp hx.fst_nhds).mul ((continuous_rad.tendsto _).comp hx.snd_nhds))
      (mul_ne_zero (rad_pos_iff.mpr hy.1).ne' (rad_pos_iff.mpr hy.2).ne')

lemma slope (u : ℝ) : TendsCAt 0 uf (fun i => (@Ω i).slope) W.slope u := by
  let e : V 4 := Pi.single 0 1
  let S (u : ℝ) := exp u • e
  have he : rad e = 1 := by simp [e, rad]
  have hr t : rad (S t) = exp t := by
    unfold S
    rw [rad_smul, abs_of_pos (exp_pos _), he, mul_one]
  have heq (W : Weight) : W.slope = fun t => W.omega (S t) 0 := by
    funext t
    rw [Weight.omega, hr, log_exp, show dir (S t) = dir e from dir_smul (exp_pos _) _]
    simp only [dir, he, inv_one, one_smul, Pi.smul_apply]
    simp [e]
  have hs : ContDiffAt ℝ 0 S u := contDiff_exp.contDiffAt.smul contDiffAt_const
  simp only [heq]
  exact (hs.tendsCAt.andThen (h.cw _ (rad_pos_iff.mp (by rw [hr]; exact exp_pos _)))).apply 0

lemma logWeight (ht : Near (𝓝 T) t) :
    Near (𝓝 (W.log T - W.offset)) (Ω.log t - Ω.offset) := by
  simp only [Weight.log, add_sub_cancel_left]
  exact ((tendsCAt_fixed (c := (0 : ℝ))).integral tendsCAt_id
    (fun u _ => tendsCAt_snd.andThen (h.slope u)) (by decide)).tendsto_apply ht

omit h in
lemma low (hy : y ∈ D₀) (hx : Near (𝓝 y) x) :
    Near (𝓝 (lo y)) (lo x) :=
  ((continuous_rad.tendsto _).comp hx.tendsto.fst_nhds).log (rad_pos_iff.mpr hy.1).ne'

lemma price_near {s : Hy ℝ} {r : ℝ} (hs : Near (𝓝 r) s)
    (hy : y ∈ D₀) (hx : Near (𝓝 y) x) :
    Near (𝓝 (price W r y + W.offset)) (price Ω s x + Ω.offset) := by
  have hl := (low hy hx).tendsto
  have hu := ((continuous_rad.tendsto _).comp hx.tendsto.snd_nhds).log (rad_pos_iff.mpr hy.2).ne'
  simp only [price, show ∀ a b c : ℝ, a-b+c = a-(b-c) from fun a b c => by ring]
  exact (hl.neg.add ((hs.tendsto.add tendsto_const_nhds).mul (hl.add hu))).sub (h.logWeight hl)

lemma cost_near {s : Hy ℝ} {r : ℝ} (hs : Near (𝓝 r) s)
    {f : ℝ → P} (hf : Ray G σ f T) (hz : Near (𝓝 (f 0)) (z 0))
    (he : Near (𝓝 (f T)) (z t)) (ht : Near (𝓝 T) t) (c : ℝ) :
    Near (𝓝 (cost W c r f T)) (cost Ω c s z t) := by
  have hh := ((h.price_near hs hf.there he).tendsto.sub (h.price_near hs hf.here hz)).add
    ((tendsto_const_nhds (x := c)).mul ht.tendsto)
  simp only [add_sub_add_right_eq_sub] at hh
  exact hh

/-- To lift an exactly null initial point, use openness of the
symbol around it; there is a nonzero momentum derivative. -/
lemma liftNull (hy : y ∈ D₀) (hp : pcar G y = 0) :
    ∃ x : Hy (V 4 × V 4), Near (𝓝 y) x ∧ Ev (pcar g x = 0) := by
  let e : P := (0, Pi.single 0 1)
  have hne : fderiv ℝ (pcar G) y e ≠ 0 := by
    change (hamVF (pcar G) y).1 0 ≠ 0
    rw [h.road.fst hy hp, Pi.smul_apply, smul_eq_mul]
    have hx := rad_pos_iff.mpr hy.1
    have hz := rad_pos_iff.mpr hy.2
    exact mul_ne_zero (by positivity) (h.road.time_ne hy hp)
  have hs : Function.Surjective (fderiv ℝ (pcar G) y) := fun a =>
    ⟨(a / fderiv ℝ (pcar G) y e) • e, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
  have hm := (h.tp hy).map_eq_of_surjective (by decide) hs
  by_contra! hn
  obtain ⟨s, hs, he⟩ := exists_set_of_near (fun x => pcar g x ≠ 0) (l := 𝓝 y)
    (fun x hx => ev_not.mpr (hn x hx))
  have hh : ∀ᶠ t in uf ×ˢ 𝓝 (pcar G y), t.2 ≠ 0 := by
    rw [← hm, eventually_map]
    filter_upwards [tendsto_fst.eventually he, tendsto_snd.eventually hs] with t h hx
    exact h _ hx

  obtain ⟨_, he⟩ := ((tendsto_id.prodMk tendsto_const_nhds).eventually hh).exists
  exact he hp

end Shadow

lemma exists_ray (hg : Road G) (hy : y ∈ D₀) (hp : pcar G y = 0)
    (hs : |σ| = 1) (ht : 0 ≤ T) :
    ∃ f : ℝ → P, f 0 = y ∧ Ray G σ f T := by
  obtain ⟨f, hf, hd, ho, hn⟩ := hg.complete hy hp
  refine ⟨fun t => f (σ*t), by simpa, hs, ht, fun _ _ => hd _, fun t _ => ?_, hn _⟩
  simpa only [mul_one] using! (ho (σ*t)).scomp t ((hasDerivAt_id' t).const_mul σ)

/-- Rate estimates pass to shadows after any slight reduction in the exponent
(for the outgoing test). -/
lemma Shadow.pass (h : Shadow g Ω G W) {c d C : ℝ} (hr : Ev (Rate k g Ω c C)) (hd : d < c) :
    Rate k G W d C := by
  intro σ f T hf ho s hs
  obtain ⟨x, hx, hp⟩ := h.liftNull hf.here hf.start
  have hz : Ev (∃ z, z 0 = x ∧ Ray g σ z T) := by
    filter_upwards [hp, h.roads, hx.tendsto ((isOpen_X.prod isOpen_X).mem_nhds hf.here)]
      with i hp hg hx'
    exact exists_ray hg hx' hp hf.abs hf.time
  obtain ⟨z, hz⟩ := ev_exists.mp hz
  have hray := hz.mono fun hh => hh.2
  have hs₀ : Near (𝓝 (f 0)) (z 0) :=
    hx.tendsto.congr' (hz.mono fun hh => hh.1.symm)
  refine (cost_mono hd.le hf.time).trans (le_of_tendsto
    (h.cost_near tendsto_const_nhds hf hs₀ (h.endpoint hf hray hs₀ tendsto_const_nhds)
      tendsto_const_nhds c) ?_)
  have ht := (h.tolerance hf.here hs₀ σ).tendsto.eventually
    (le_mem_nhds ((neg_lt_neg hd).trans_le ho))
  filter_upwards [ht, hray, hr] with i ho hf hr
  exact hr _ _ _ hf ho _ hs

/-! ### Producing certificates -/

private def Test (k : ℕ) (G : Tensor) (W : Weight) (c C L σ : ℝ) : Prop :=
  ∀ f T s, f 0 ∈ base → Ray G σ f T → -c ≤ tol G σ (f 0) → T ≤ L →
    s ∈ Icc 0 (k : ℝ) →
      cost W c s f T < C ∧ (T = L →
        cost W c s f T < 0 ∧ 0 < tol G σ (f T) ∧ lo (f 0) < lo (f T))

variable {c C L : ℝ}

lemma cert (hl : 1 ≤ L) (hp : Test k G W c C L 1) (hn : Test k G W c C L (-1)) :
    Certificate k G W c C := by
  intro σ f T s hx hr ho hs
  have h : Test k G W c C L σ := by
    rcases (abs_eq zero_le_one).mp hr.abs with rfl | rfl
    · exact hp
    · exact hn
  rcases le_total T L with ht | ht
  · exact .inl (h _ _ _ hx hr ho ht hs).1.le
  obtain ⟨hc, ho', hg⟩ := (h _ _ _ hx (hr.shorten ⟨zero_le_one.trans hl, ht⟩)
    ho le_rfl hs).2 rfl
  exact .inr ⟨L, ⟨hl, ht⟩, ho'.le, hg.le, hc.le⟩

lemma Shadow.test (h : Shadow g Ω G W) (hh : Test k G W c C L σ) :
    Ev (Test k g Ω c C L σ) := by
  unfold Test
  refine ev_forall.mpr fun z => ev_forall.mpr fun t => ev_forall.mpr fun s =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hr => ev_imp.mpr fun ho =>
      ev_imp.mpr fun hl => ev_imp.mpr fun hs => ?_
  obtain ⟨y, hy, hy'⟩ := compact_near compact_base hx
  obtain ⟨r, hk, hk'⟩ := compact_near isCompact_Icc hs
  obtain ⟨T, ht, ht'⟩ := compact_near (s := Icc 0 L) isCompact_Icc
    (ev_and.mpr ⟨hr.mono (fun hr => hr.time), hl⟩)
  have hp : pcar G y = 0 :=
    tendsto_nhds_unique ((h.tp (dom_base hy)).tendsto_apply hy')
      (tendsto_const_nhds.congr' (hr.mono fun hr => hr.start.symm))
  have hab : |σ| = 1 := ev_const.mp (hr.mono fun hr => hr.abs)
  obtain ⟨f, rfl, hf⟩ := exists_ray h.road (dom_base hy) hp hab ht.1
  have ho' := ge_of_tendsto (h.tolerance hf.here hy' σ) ho
  obtain ⟨hc, he⟩ := hh f T r hy hf ho' ht.2 hk
  have hend := h.endpoint hf hr hy' ht'
  have hcost := (h.cost_near hk' hf hy' hend ht' c).tendsto
  refine ev_and.mpr ⟨hcost.eventually (gt_mem_nhds hc), ev_imp.mpr fun htL => ?_⟩
  have heq : T = L :=
    tendsto_nhds_unique ht'.tendsto (tendsto_const_nhds.congr' (htL.mono fun h => h.symm))
  obtain ⟨hc, ho, hl⟩ := he heq
  exact ev_and.mpr ⟨hcost.eventually (gt_mem_nhds hc), ev_and.mpr
    ⟨(h.tolerance hf.there hend σ).tendsto.eventually (lt_mem_nhds ho),
     (low hf.here hy').tendsto.eventually_lt (low hf.there hend).tendsto hl⟩⟩

/-- Given a shadow with Slant, choose a block duration L large
enough. Up to that duration, cost is bounded; at that duration the
cost is negative for any slightly relaxed rate, the radius has
increased, and the outgoing test is strictly positive. Use this
strict test on a compact base, hence get certificates. We return all
sufficiently loose constants to facilitate uniformization. -/
lemma Shadow.certificate (h : Shadow g Ω G W) (hs : Slant k W G) :
    ∃ A : ℝ, Ev (∀ B ≥ A, Certificate k g Ω B⁻¹ B) := by
  obtain ⟨a, ha, M, hr⟩ := hs.rate
  obtain ⟨d, hd, m, hm, N, _, he⟩ := escape h.road
  let c := min (a/2) d
  have hc : 0 < c := lt_min (half_pos ha) hd
  have hc' : c < a := lt_of_le_of_lt (min_le_left ..) (half_lt_self ha)
  obtain ⟨L, hL, hN, hM⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_gt_atTop (N/m)).and (eventually_gt_atTop (M/(a-c))))).exists
  have ht (σ) : Test k G W c (M+1) L σ := by
    intro f T s _ hf ho _ hk
    have h₁ := hr _ _ _ hf ((neg_le_neg hc'.le).trans ho) s hk
    refine ⟨lt_of_le_of_lt ((cost_mono hc'.le hf.time).trans h₁) (lt_add_one _), ?_⟩
    rintro rfl
    obtain ⟨hg, hout⟩ := he _ _ _ hf ((neg_le_neg (min_le_right ..)).trans ho)
    refine ⟨?_, hout hL, ?_⟩
    · unfold cost at h₁ ⊢
      linarith only [h₁, (div_lt_iff₀ (sub_pos.mpr hc')).mp hM]
    · linarith only [hg, (div_lt_iff₀ hm).mp hN]
  refine ⟨max (M+1) c⁻¹, ?_⟩
  filter_upwards [h.test (ht 1), h.test (ht (-1))] with i hp hn B hB
  obtain ⟨hB, hb⟩ := max_le_iff.mp hB
  have hb' := inv_anti₀ (inv_pos.mpr hc) hb
  rw [inv_inv] at hb'
  exact (cert hL hp hn).mono hb' hB

/-! ## Uniformity and ends

Every scroll has a certificate (or this works at exterior scales).
Use underspill for common constants. Note L above was free to
depend on the profile: we don't try for a common block duration in
the certificate.
-/

lemma roads (bg : Dial.Bounded 3 g) (hs : Safe g) :
    Ev (Road g) :=
  (ev_and.mpr ⟨(bg.lower (by decide : 2 ≤ 3)).mem, hs.robust⟩).mono fun h => ⟨h.1, h.2⟩

lemma scroll_road (hg : Road G) (i : ℤ) : Road (scroll i G) :=
  ⟨Cb.recenter hg.cg i, let ⟨K, hk, hm, hs⟩ := hg.robust
                     ⟨K, hk, fun _ hx => hm ((dy_eq_zero i).not.mpr hx), hs⟩⟩

lemma shadow (bg : Dial.Bounded 3 g) (bw : Dial.Bounded 1 Ω.omega)
    (hs : Safe g) {i : Hy ℤ} (hp : SlantProfile k g Ω i G W) :
    Shadow (scroll i g) (Ω.roll i) G W := by
  obtain ⟨b, _, _, _, hg, hw⟩ := hp
  refine ⟨(roads bg hs).mono (fun hg => scroll_road hg _),
    ⟨Cb.lower b (by decide), hs.profile_robust hg⟩, ?_, ?_⟩
  · exact cd_ascoli_ultra (bg.recenter i) hg (by decide : 2 < 3)
  · simp only [Weight.roll_omega]
    exact cd_ascoli_ultra (bw.recenter i) hw (by decide : 0 < 1)

lemma uniform (bg : Dial.Bounded 3 g) {D : ℝ} (hw : Ev (Ω.Control 2 D))
    (h : ∀ i : Hy ℤ, ∃ G W, SlantProfile k g Ω i G W) :
    ∃ c > 0, ∃ C > 0, ∀ (i : Hy ℤ) (G : Tensor) (W : Weight),
      SlantProfile k g Ω i G W → WDZ.HamiltonBound W.val c C k G := by
  have bw : Dial.Bounded 1 Ω.omega := Dial.Bounded.of_ball
    (hw.mono fun hw => (hw.lower (by decide : 1 ≤ 2)).cd_omega)
  have hs := Safe.of_scroll (bg.lower (by decide)) fun i =>
    let ⟨_, _, _, hg, _, _, hn, _⟩ := h i
    ⟨_, hg, hn⟩
  obtain ⟨A, hA, hcert⟩ := uniform_constant
    (fun B i => Certificate k (scroll i g) (Ω.roll i) B⁻¹ B)
    (fun i => let ⟨_, _, hp⟩ := h i
              (shadow bg bw hs hp).certificate hp.2.2.2.1)
  have hc := inv_pos.mpr hA
  refine ⟨_, half_pos hc, exp (max A 0), exp_pos _, fun i G W hp => ?_⟩
  refine ((shadow bg bw hs hp).pass ?_ (half_lt_self hc)).bound
  filter_upwards [hcert, roads bg hs, hw] with _ hcert hg hw
  exact (of_certificate hg hw.proper hc.le hcert).roll hw.proper _

lemma int_alt (i : Hy ℤ) :
    (∀ n : ℕ, Ev (n < i.natAbs)) ∨ (∃ r : ℤ, Ev (i = r)) := by
  rcases int_cases i with h | h | h
  · exact .inl fun n => (h.tendsto.eventually (eventually_gt_atTop (n : ℤ))).mono
      (fun _ hn => by omega)
  · exact .inl fun n => (h.tendsto.eventually (eventually_lt_atBot (-(n : ℤ)))).mono
      (fun _ hn => by omega)
  · exact .inr h

lemma ends (bg : Cb 3 G) (hg : Good G) (hw : W.Proper)
    (h : ∀ i : Hy ℤ, (∀ n : ℕ, Ev (n < i.natAbs)) →
      ∃ G' W', SlantProfile k G W i G' W') :
    Slant k W G := by
  have bw : Dial.Bounded 1 W.omega := Cb.bounded (hw.cd_omega 1)
  have hs : Safe G := by
    refine Safe.of_scroll (bg.lower (by decide)).bounded fun i => ?_
    rcases int_alt i with hi | ⟨r, hr⟩
    · obtain ⟨_, _, _, hg', _, _, hn, _⟩ := h i hi
      exact ⟨_, hg', hn⟩
    · exact ⟨scroll r G, good_recenter hg r,
        tendsto_const_nhds.congr' (hr.mono fun he => by beta_reduce; rw [he])⟩
  obtain ⟨A, hA, hcert⟩ := uniform_constant
    (fun B i => B ≤ |shift i| → Certificate k (scroll i G) (W.roll i) B⁻¹ B)
    (fun i => by
      rcases int_alt i with hi | ⟨r, hr⟩
      · obtain ⟨_, _, hp⟩ := h i hi
        obtain ⟨a, ha⟩ := (shadow bg.bounded bw hs hp).certificate hp.2.2.2.1
        exact ⟨a, ha.mono fun h B hB _ => h B hB⟩
      · refine ⟨|shift r|+1, ?_⟩
        filter_upwards [hr] with _ he B hB hn
        rw [he] at hn
        exact ((lt_add_one _).not_ge (hB.trans hn)).elim)
  exact of_exterior (ev_const.mp (roads bg.bounded hs)) hw (inv_pos.mpr hA) hA.le A
    (ev_const.mp hcert)

public theorem provider [HamAPI] : SlantAPI where
  roll _ _ hp hs := roll hp hs
  stationary := stationary
  large hb hr := large ⟨Cb.lower hb (by decide), hr⟩
  ends := ends
  uniform bg hw := uniform bg hw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Slant.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Slant
