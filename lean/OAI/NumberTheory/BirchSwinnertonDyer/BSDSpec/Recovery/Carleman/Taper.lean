module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Outline
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Filter Set
open scoped Topology

def radial (H : ℕ) (z : ℂ) : ℝ :=
  2 * rad H * (rad H - ‖z-1‖) - 1

def χ (H : ℕ) (z : ℂ) : ℝ := min (max (radial H z) 0) 1

/-- C¹ window for the proof, *not* for use in the algorithm. -/
structure Frame (H : ℕ) (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 f
  lip (z w : ℂ) : dist (f z) (f w) ≤ (H:ℝ)^2 * dist z w
  support : tsupport f ⊆ win H
  full {z : ℂ} : 1 / rad H < gap H z → ‖z‖ < (H:ℝ)^3 → f z = 1

namespace Smooth

-- The square of the positive part is differentiable even at the origin.
private lemma hinge (x : ℝ) : HasDerivAt (fun x : ℝ => (max x 0)^2) (2*max x 0) x := by
  have hl (hx : x ≤ 0) :
      HasDerivWithinAt (fun x : ℝ => (max x 0)^2) (2*max x 0) (Iic 0) x := by
    rw [max_eq_right hx, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem
      (fun y hy => by rw [max_eq_right (mem_Iic.mp hy)]; norm_num) hx
  have hr (hx : 0 ≤ x) :
      HasDerivWithinAt (fun x : ℝ => (max x 0)^2) (2*max x 0) (Ici 0) x := by
    have h : HasDerivAt (fun x : ℝ => x^2) (2*max x 0) x := by
      simpa [max_eq_left hx] using hasDerivAt_pow 2 x
    exact h.hasDerivWithinAt.congr_of_mem
      (fun y hy => by rw [max_eq_left (mem_Ici.mp hy)]) hx
  rcases lt_trichotomy x 0 with hx|hx|hx
  · exact (hl hx.le).hasDerivAt (Iic_mem_nhds hx)
  · exact ((hl hx.le).union (hr hx.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (hr hx.le).hasDerivAt (Ici_mem_nhds hx)

private def P (d x : ℝ) :=
  (3*(max x 0)^2 - 4*(max (x-d) 0)^2 + (max (x-2*d) 0)^2) / (4*d)

private def Q (d x : ℝ) :=
  (3*max x 0 - 4*max (x-d) 0 + max (x-2*d) 0) / (2*d)

private def step (d x : ℝ) := P d x + (1-x) - P d (1-x)

private lemma P_deriv (d x : ℝ) : HasDerivAt (P d) (Q d x) x := by
  have h (b : ℝ) := (hinge _).comp x ((hasDerivAt_id' x).sub_const b)
  refine (((((hinge x).const_mul 3).sub ((h d).const_mul 4)).add (h (2*d))).div_const
    (4*d)).congr_deriv ?_
  unfold Q
  ring

private lemma step_deriv (d x : ℝ) :
    HasDerivAt (step d) (Q d x + Q d (1-x) - 1) x := by
  have a := (hasDerivAt_id' x).const_sub 1
  exact (((P_deriv d x).add a).sub ((P_deriv d _).comp x a)).congr_deriv (by ring)

private lemma smooth (d : ℝ) : ContDiff ℝ 1 (step d) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (step_deriv d x).differentiableAt, ?_⟩
  rw [funext fun x => (step_deriv d x).deriv]
  unfold Q
  fun_prop

variable {d x : ℝ}

private lemma P_zero (hd : 0 < d) (hx : x ≤ 0) : P d x = 0 := by
  rw [P, max_eq_right hx, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma P_hi (hd : 0 < d) (hx : 2*d ≤ x) : P d x = x := by
  rw [P, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    div_eq_iff (by positivity)]
  ring

private lemma Q_hi (hd : 0 < d) (hx : 2*d ≤ x) : Q d x = 1 := by
  rw [Q, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    div_eq_iff (by positivity)]
  ring

private lemma Q_bound (hd : 0 < d) (x : ℝ) : 0 ≤ Q d x ∧ Q d x ≤ 2 := by
  rw [Q, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

private lemma deriv_bound (hd : 0 < d) (he : d ≤ 1/4) (x : ℝ) :
    0 ≤ deriv (step d) x ∧ deriv (step d) x ≤ 2 := by
  rw [(step_deriv d x).deriv]
  rcases le_total (2*d) x with a|a
  · simpa only [Q_hi hd a, add_sub_cancel_left] using Q_bound hd (1-x)
  · simpa only [Q_hi hd (show 2*d ≤ 1-x by linarith), add_sub_cancel_right] using Q_bound hd x

private lemma step_zero (hd : 0 < d) (he : d ≤ 1/4) (hx : x ≤ 0) : step d x = 0 := by
  rw [step, P_zero hd hx, P_hi hd (by linarith)]
  ring

private lemma step_one (hd : 0 < d) (he : d ≤ 1/4) (hx : 1 ≤ x) : step d x = 1 := by
  rw [step, P_hi hd (by linarith), P_zero hd (by linarith)]
  ring

private lemma eventually_step (x : ℝ) : ∀ᶠ d in 𝓝[>] (0:ℝ),
    step d x = min (max x 0) 1 := by
  have small (b : ℝ) (hb : 0 < b) : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ b :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hb)
  rcases le_or_gt x 0 with a|a
  · filter_upwards [self_mem_nhdsWithin, small (1/4) (by norm_num)] with d hd he
    rw [step_zero hd he a, max_eq_right a, min_eq_left (by norm_num)]
  rcases le_or_gt 1 x with b|b
  · filter_upwards [self_mem_nhdsWithin, small (1/4) (by norm_num)] with d hd he
    rw [step_one hd he b, max_eq_left a.le, min_eq_right b]
  filter_upwards [self_mem_nhdsWithin, small (x/2) (by linarith),
    small ((1-x)/2) (by linarith)] with d hd h1 h2
  rw [step, P_hi hd (by linarith), P_hi hd (by linarith), max_eq_left a.le, min_eq_left b.le]
  ring

structure Ramp (g : ℝ → ℝ) : Prop where
  low {x : ℝ} : x ≤ 0 → g x = 0
  high {x : ℝ} : 1 ≤ x → g x = 1
  bound (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1
  lip : LipschitzWith 2 g
  nice : ContDiff ℝ 1 g

private lemma exists_ramp {S : Set ℂ} (hS : S.Finite) (H : ℕ) :
    ∃ g, Ramp g ∧ ∀ z ∈ S, g (radial H z) = χ H z := by
  have a : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ z ∈ S, step d (radial H z) = χ H z :=
    (eventually_all_finite hS).mpr fun z _ => eventually_step _
  obtain ⟨d, ha, hd, he⟩ := (a.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0:ℝ) (1/4) from
    Ioc_mem_nhdsGT (by norm_num))).exists
  refine ⟨_, ⟨step_zero hd he, step_one hd he, fun x => ?_, ?_, smooth d⟩, ha⟩
  · have m := monotone_of_deriv_nonneg ((smooth d).differentiable one_ne_zero)
      (fun x => (deriv_bound hd he x).1)
    rw [← step_zero hd he (min_le_right x 0), ← step_one hd he (le_max_right x 1)]
    exact ⟨m (min_le_left ..), m (le_max_left ..)⟩
  · apply lipschitzWith_of_nnnorm_deriv_le ((smooth d).differentiable one_ne_zero)
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg (deriv_bound hd he x).1]
    simpa using (deriv_bound hd he x).2

end Smooth

lemma left_dist {z : ℂ} (hz : z.re ≤ 1/2) : ‖z‖ ≤ ‖z-1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im]
  linarith

private lemma right_dist {z : ℂ} (hz : 1 ≤ z.re) : ‖z-1‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im]
  linarith

variable {H N : ℕ} {z : ℂ}

namespace Smooth

private def vertical (H : ℕ) (z : ℂ) :=
  2 * rad H * (z.re - 1) - 1

private def outer (H : ℕ) (z : ℂ) :=
  2 * rad H * ((H:ℝ)^3 - ‖z-1‖) + 1

private def cloth (H : ℕ) (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  (g (radial H z) + g (vertical H z) * (g (outer H z) - g (radial H z)) : ℝ)

variable (h : Scale H N) {g : ℝ → ℝ} (r : Ramp g)

section
include h

private lemma rad_cube : rad H ≤ (H:ℝ)^3 := by
  unfold rad
  linarith [le_self_pow₀ (show (1:ℝ) ≤ H by linarith [h.big]) (by decide : 3 ≠ 0)]

private lemma side (hz : z.re ≤ 1) : vertical H z ≤ 0 := by
  unfold vertical
  linarith [mul_nonpos_of_nonneg_of_nonpos h.rpos.le (sub_nonpos.mpr hz)]

private lemma top (hz : ‖z-1‖ ≤ (H:ℝ)^3) : 1 ≤ outer H z := by
  unfold outer
  linarith [mul_nonneg h.rpos.le (sub_nonneg.mpr hz)]

private lemma radial_pos (hz : 0 < radial H z) : ‖z-1‖ < rad H := by
  unfold radial at hz
  apply lt_of_mul_lt_mul_left _ h.rpos.le
  linarith

private lemma radial_gap (hz : 0 < radial H z) : 1 / (2 * rad H) ≤ gap H z := by
  unfold radial at hz
  apply le_max_of_le_left
  rw [div_le_iff₀ (by linarith [h.rpos])]
  linarith

private lemma core_radius (hx : 1 / rad H < rad H - ‖z-1‖) : 1 ≤ radial H z := by
  rw [div_lt_iff₀ h.rpos] at hx
  unfold radial
  linarith

private lemma central (hz : ‖z-1‖ ≤ 1) : 1 ≤ radial H z := by
  apply core_radius h
  have : 1 / rad H ≤ 1 := (div_le_iff₀ h.rpos).mpr (by linarith [h.rad_one])
  unfold rad at *
  linarith [h.big]

include r

private lemma full_circle (hz : 1 ≤ radial H z) : cloth H g z = 1 := by
  have hi := top h ((radial_pos h (lt_of_lt_of_le (by norm_num) hz)).le.trans (rad_cube h))
  simp [cloth, r.high hz, r.high hi]

private lemma full (hx : 1 / rad H < gap H z) (hz : ‖z‖ < (H:ℝ)^3) :
    cloth H g z = 1 := by
  rcases lt_max_iff.mp hx with hr|hv
  · exact full_circle h r (core_radius h hr)
  have hv' : 1 ≤ vertical H z := by
    rw [div_lt_iff₀ h.rpos] at hv
    unfold vertical
    linarith
  have ho := top h ((right_dist
    (by linarith [div_pos one_pos h.rpos])).trans hz.le)
  simp [cloth, r.high hv', r.high ho]

private lemma agree (hz : z.re ≤ 1) : cloth H g z = g (radial H z) := by
  simp [cloth, r.low (side h hz)]

private lemma smooth_cloth : ContDiff ℝ 1 (cloth H g) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 1
  · subst z
    refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 1) ?_
    filter_upwards [Metric.closedBall_mem_nhds (1:ℂ) one_pos] with w hw
    exact full_circle h r (central h (by rwa [← dist_eq_norm_sub]))
  have hn : ContDiffAt ℝ 1 (fun w => ‖w-1‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hz)
  have hc : ContDiffAt ℝ 1 re z := reCLM.contDiff.contDiffAt
  have hr : ContDiffAt ℝ 1 (radial H) z := by unfold radial; fun_prop
  have hv : ContDiffAt ℝ 1 (vertical H) z := by unfold vertical; fun_prop
  have ho : ContDiffAt ℝ 1 (outer H) z := by unfold outer; fun_prop
  have a := r.nice.comp_contDiffAt z hr
  exact ofRealCLM.contDiff.comp_contDiffAt z
    (a.add ((r.nice.comp_contDiffAt z hv).mul ((r.nice.comp_contDiffAt z ho).sub a)))

private lemma used (hz : cloth H g z ≠ 0) :
    1 / (2 * rad H) ≤ gap H z ∧ ‖z-1‖ ≤ (H:ℝ)^3 + 1 := by
  rcases le_or_gt (radial H z) 0 with hr|hr
  · have hv : 0 < vertical H z := by
      by_contra! e
      exact hz (by simp [cloth, r.low hr, r.low e])
    have ho : 0 < outer H z := by
      by_contra! e
      exact hz (by simp [cloth, r.low hr, r.low e])
    constructor
    · apply le_max_of_le_right
      rw [div_le_iff₀ (by linarith [h.rpos])]
      unfold vertical at hv
      linarith
    · apply le_of_mul_le_mul_left _ h.rpos
      unfold outer at ho
      linarith [h.rad_one]
  exact ⟨radial_gap h hr, by linarith [radial_pos h hr, rad_cube h]⟩

private lemma support : tsupport (cloth H g) ⊆ win H := by
  apply closure_minimal _ ((isClosed_le continuous_const (gap_lip H).continuous).inter
    (isClosed_le continuous_norm continuous_const))
  intro z hz
  obtain ⟨hx,hn⟩ := used h r hz
  constructor
  · exact (div_le_div_of_nonneg_left zero_le_one
      (by linarith [h.rpos]) (by linarith [h.rpos])).trans hx
  · have := norm_le_norm_sub_add z 1
    rw [norm_one] at this
    change ‖z‖ ≤ 3 * (H:ℝ)^3
    linarith [rad_cube h, h.rad_one]

end

private lemma mul_bd (a b c d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    dist (a*b) (c*d) ≤ dist a c + dist b d := by
  simp only [Real.dist_eq]
  rw [show a*b - c*d = (a-c)*d + (b-d)*a by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
    (mul_le_of_le_one_right (abs_nonneg _) ha)

include h

private lemma diff_aux {f : ℂ → ℝ} {c : ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith (2 * H) (fun z => 2 * rad H * f z + c) := by
  refine .of_dist_le_mul (fun z w => ?_)
  have hx := hf.dist_le_mul z w
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hx
  push_cast
  rw [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (by linarith [h.rpos] : 0 < 2 * rad H)]
  exact mul_le_mul (by unfold rad; linarith) hx (abs_nonneg _) (by positivity)

private lemma radial_aux (R c : ℝ) :
    LipschitzWith (2 * H) (fun z : ℂ => 2 * rad H * (R - ‖z-1‖) + c) :=
  diff_aux h (.of_dist_le_mul (fun x y => by
    simpa [dist_eq_norm_sub, abs_sub_comm] using abs_norm_sub_norm_le (x-1) (y-1)))

private lemma radial_lip : LipschitzWith (2 * H) (radial H) :=
  radial_aux h _ _

include r

private lemma cloth_lip (z w : ℂ) :
    dist (cloth H g z) (cloth H g w) ≤ (H:ℝ)^2 * dist z w := by
  have hv : LipschitzWith (2 * H) (vertical H) :=
    diff_aux h (.of_dist_le_mul (fun x y => by
      simpa [dist_eq_norm_sub] using abs_re_le_norm (x-y)))
  have ho : LipschitzWith (2 * H) (outer H) := radial_aux h _ _
  unfold cloth
  rw [show ∀ a b : ℝ, dist (a:ℂ) b = dist a b from ofRealLI.dist_map]
  have hx {x : ℝ} : |g x| ≤ 1 := by rw [abs_of_nonneg (r.bound x).1]; exact (r.bound x).2
  have hy {x y : ℝ} : |g x - g y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(r.bound x).1, (r.bound x).2, (r.bound y).1, (r.bound y).2]
  have kr := r.lip.comp (radial_lip h)
  have ko := (r.lip.comp ho).sub kr
  refine (dist_add_add_le ..).trans ((add_le_add (kr.dist_le_mul z w)
    ((mul_bd _ _ _ _ hx hy).trans (add_le_add ((r.lip.comp hv).dist_le_mul z w)
      (ko.dist_le_mul z w)))).trans ?_)
  push_cast
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h.big]) dist_nonneg

end Smooth

lemma abs_χ (H : ℕ) (z : ℂ) : |χ H z| ≤ 1 := by
  unfold χ
  rw [abs_of_nonneg (le_min (le_max_right ..) zero_le_one)]
  exact min_le_right ..

private lemma pos_χ (hz : χ H z ≠ 0) : 0 < radial H z := by
  by_contra! hr
  exact hz (by simp [χ, max_eq_right hr])

namespace Scale

open Smooth

variable (h : Scale H N)
include h

lemma frame {S : Set ℂ} (hS : S.Finite) :
    ∃ f, Frame H f ∧ ∀ z ∈ S, z.re ≤ 1 → f z = χ H z := by
  obtain ⟨g,r,eq⟩ := exists_ramp hS H
  exact ⟨_, ⟨smooth_cloth h r, cloth_lip h r, support h r, full h r⟩,
    fun z hz hl => by rw [agree h r hl, eq z hz]⟩

lemma lip_chi (z w : ℂ) :
    |χ H z - χ H w| ≤ 2 * H * dist z w := by
  have k : LipschitzWith (2 * H) (χ H) := by
    simpa using! ((radial_lip h).max (.const 0)).min (.const 1)
  simpa [Real.dist_eq] using k.dist_le_mul z w

lemma chi_radius (hz : χ H z ≠ 0) : ‖z-1‖ < rad H := radial_pos h (pos_χ hz)

lemma chi_ball (hz : χ H z ≠ 0) {w : ℂ} (hw : dist w z ≤ 1 / (4 * rad H)) :
    w ∈ win H := by
  constructor
  · have hx := gap_dist H z w
    rw [dist_comm] at hx
    have e : 1 / (2 * rad H) = 2 * (1 / (4 * rad H)) := by ring
    linarith [radial_gap h (pos_χ hz)]
  rw [dist_eq_norm_sub] at hw
  have h1 : ‖w-z‖ ≤ 1 :=
    hw.trans ((div_le_iff₀ (by linarith [h.rpos])).mpr (by linarith [h.rad_one]))
  have := norm_le_norm_sub_add z 1
  rw [norm_one] at this
  linarith [h.chi_radius hz, norm_le_norm_sub_add w z, h.rad_one, rad_cube h]

lemma chi_win (hz : χ H z ≠ 0) : z ∈ win H :=
  h.chi_ball hz (by have := h.rpos; rw [dist_self]; positivity)

lemma full_chi (hz : z ∈ fieldOfView H) (hl : z.re ≤ 1) : χ H z = 1 := by
  rcases lt_max_iff.mp hz.1 with h1|h2
  · have c : 1 / rad H ≤ 1 := (div_le_iff₀ h.rpos).mpr (by linarith [h.rad_one])
    exact min_eq_right ((core_radius h (by linarith)).trans (le_max_left ..))
  linarith

end Scale

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
