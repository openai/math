module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Equations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Tactic.Module
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Squash coordinates across the front

Our coordinates open up the thin layers, while leaving the incoming
null variable scaled linearly. They allow us to work with a smooth
limit system. We refer to points going back to physical space as being
squashed. There is a tunable amount of squash, useful for the
deformation of metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions
open scoped RealLinear

open _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

open scoped Real

/-! ## The squash in one dimension -/

def hatBase (v : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2000000 * v)

def hat (v : ℝ) : ℝ := hatBase (v ^ 2)

lemma hatBase_smooth : ContDiff ℝ ∞ hatBase :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma hat_smooth : ContDiff ℝ ∞ hat :=
  hatBase_smooth.comp (contDiff_id.pow 2)

lemma hat_nonneg (v) : 0 ≤ hat v := Real.smoothTransition.nonneg _
lemma hat_le_one (v) : hat v ≤ 1 := Real.smoothTransition.le_one _

lemma hat_one {v} (hv : |v| ≤ 0.0005) : hat v = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs v, abs_nonneg v])

lemma hat_zero {v} (hv : 0.001 ≤ |v|) : hat v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs v])

def ease (v : ℝ) := -v * deriv hat v

lemma ease_smooth : ContDiff ℝ ∞ ease :=
  contDiff_id.neg.mul (contDiff_infty_iff_deriv.mp hat_smooth).2

lemma ease_nonneg (v) : 0 ≤ ease v := by
  have ha : Antitone hatBase :=
    fun _ _ he => Real.smoothTransition.monotone (by linarith)
  have h := ((hatBase_smooth.differentiable (by simp) _).hasDerivAt.comp v
    (hasDerivAt_pow 2 v)).deriv
  rw [ease, show deriv hat v = _ from h]
  convert! mul_nonneg (neg_nonneg.mpr (ha.deriv_nonpos (x := v ^ 2)))
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sq_nonneg v)) using 1
  norm_num; ring

def squeeze (k v : ℝ) : ℝ := Real.exp (-(k ^ 2 * hat v))

def warp (k v : ℝ) : ℝ := squeeze k v * v

def slope (k v : ℝ) : ℝ := squeeze k v * (1 + k ^ 2 * ease v)

lemma squeeze_smooth : ContDiff ℝ ∞ (fun y : ℝ × ℝ => squeeze y.1 y.2) :=
  ((contDiff_fst.pow _).mul (hat_smooth.comp contDiff_snd)).neg.exp

lemma warp_smooth : ContDiff ℝ ∞ (fun y : ℝ × ℝ => warp y.1 y.2) :=
  squeeze_smooth.mul contDiff_snd

lemma slope_smooth : ContDiff ℝ ∞ (fun y : ℝ × ℝ => slope y.1 y.2) :=
  squeeze_smooth.mul
    (contDiff_const.add ((contDiff_fst.pow _).mul (ease_smooth.comp contDiff_snd)))

lemma squeeze_pos (k v) : 0 < squeeze k v := Real.exp_pos _

lemma squeeze_le_one (k v) : squeeze k v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (hat_nonneg _)))

lemma slope_min (k v) : squeeze k v ≤ slope k v :=
  le_mul_of_one_le_right (squeeze_pos _ _).le
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (ease_nonneg _)))

lemma slope_pos (k v) : 0 < slope k v :=
  (squeeze_pos _ _).trans_le (slope_min _ _)

lemma warp_far (k) {v} (h : 0.001 ≤ |v|) : warp k v = v := by
  simp [warp, squeeze, hat_zero h]

lemma warp_zero (v) : warp 0 v = v := by simp [warp, squeeze]

lemma warp_close (k v) : |warp k v - v| ≤ 0.001 := by
  rcases le_total 0.001 |v| with h|h
  · rw [warp_far k h]; norm_num
  rw [warp, ← sub_one_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg v)
    (by rlinear [squeeze_pos k v, squeeze_le_one k v])).trans h

lemma warp_deriv (k v) : HasDerivAt (warp k) (slope k v) v := by
  have hd := (hat_smooth.differentiable (by simp) v).hasDerivAt
  convert! (hd.const_mul (k ^ 2)).neg.exp.mul (hasDerivAt_id' v) using 1
  rw [slope, squeeze, ease, Pi.neg_apply]
  ring

lemma slope_far (k) {v} (h : 0.001 < |v|) : slope k v = 1 :=
  (warp_deriv k v).unique ((hasDerivAt_id v).congr_of_eventuallyEq
    ((continuous_abs.continuousAt.eventually (le_mem_nhds h)).mono fun _ hy => warp_far k hy))

lemma warp_bij (k) : Function.Bijective (warp k) := by
  have hm : StrictMono (warp k) :=
    strictMono_of_deriv_pos fun v => (warp_deriv k v).deriv.symm ▸ slope_pos k v
  refine ⟨hm.injective, fun a => ?_⟩
  have hc : Continuous (warp k) :=
    continuous_iff_continuousAt.mpr fun v => (warp_deriv k v).continuousAt
  have ht : a ∈ Set.Icc (warp k (a - 1)) (warp k (a + 1)) :=
    ⟨by rlinear [warp_close k (a - 1)], by rlinear [warp_close k (a + 1)]⟩
  obtain ⟨v, _, e⟩ := intermediate_value_Icc (by rlinear) hc.continuousOn ht
  exact ⟨v, e⟩

def openUp (k : ℝ) : ℝ → ℝ := Function.invFun (warp k)

lemma open_warp (k v) : openUp k (warp k v) = v :=
  Function.leftInverse_invFun (warp_bij k).1 v

lemma warp_open (k a) : warp k (openUp k a) = a :=
  Function.rightInverse_invFun (warp_bij k).2 a

lemma open_zero (a) : openUp 0 a = a := by
  simpa only [warp_zero] using warp_open 0 a

attribute [local irreducible] warp slope openUp

lemma open_smooth : ContDiff ℝ ∞ (fun y : ℝ × ℝ => openUp y.1 y.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨k, a⟩
  obtain ⟨v, rfl⟩ := (warp_bij k).2 a
  let f (y : ℝ × ℝ) := (y.1, warp y.1 y.2)
  let x := (k, v)
  have hc : ContDiffAt ℝ ∞ f x :=
    contDiffAt_fst.prodMk warp_smooth.contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let L := fderiv ℝ f x
  have hd : HasFDerivAt f L x := (hc.differentiableAt hn).hasFDerivAt
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨s, t⟩ h
    have he := hd.fst.unique (hasFDerivAt_fst (𝕜 := ℝ))
    have he' := DFunLike.congr_fun he (s, t)
    change (L (s, t)).1 = s at he'
    rw [h] at he'
    change 0 = s at he'
    subst s
    have e := DFunLike.congr_fun ((hd.snd.comp v ((hasFDerivAt_const k v).prodMk
      (hasFDerivAt_id v))).unique (warp_deriv k v).hasFDerivAt) t
    change (L (0, t)).2 = t * slope k v at e
    rw [h] at e
    exact Prod.ext rfl ((mul_eq_zero.mp e.symm).resolve_right (slope_pos k v).ne')
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := L.toLinearMap) hi))
  have he : HasFDerivAt f (E : _ →L[ℝ] _) x := hd
  refine (hc.to_localInverse he hn).snd.congr_of_eventuallyEq ?_
  exact (hc.hasStrictFDerivAt' he hn).eventually_right_inverse.mono fun _ eq =>
    (congrArg (fun y => openUp y.1 y.2) eq.symm).trans (open_warp ..)

lemma open_deriv (k a) : HasDerivAt (openUp k) (slope k (openUp k a))⁻¹ a := by
  have hc : Continuous (openUp k) :=
    open_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact (warp_deriv k (openUp k a)).of_local_left_inverse hc.continuousAt
    (slope_pos ..).ne' (.of_forall (warp_open k))

/-! ## The coordinates

`χ` and `n` are used on either side (radius, direction).
`front` is the new, opened retarded coordinate. `tail` is the rescaled
advanced coordinate. On returning to physical space we refer to these
as `U`, `adv`. We also use scaled physical variables (time offset
`τ`, radius offset `ρ`, retarded `ret`).
-/

def χ (x : X) := rad (sp x)
def n (x : X) := (χ x)⁻¹ • sp x

lemma unit_n {x} (h : 0 < χ x) : rad (n x) = 1 := by
  rw [n, rad_smul, abs_of_pos (inv_pos.mpr h), ← χ, inv_mul_cancel₀ h.ne']

lemma recover_sp {x} (h : 0 < χ x) : χ x • n x = sp x := by
  rw [n, smul_inv_smul₀ h.ne']

def polar (x : X) (t r : ℝ) := tx t (r • n x)

lemma polar_coords {x} (h : 0 < χ x) (t) {r} (hr : 0 < r) :
    polar x t r 0 = t ∧ χ (polar x t r) = r ∧ n (polar x t r) = n x := by
  have he : χ (polar x t r) = r := by
    rw [χ, polar, sp_tx, rad_smul, abs_of_pos hr, unit_n h, mul_one]
  exact ⟨tx_zero .., he, by rw [n, he, polar, sp_tx, inv_smul_smul₀ hr.ne']⟩

def front (y : X) := χ y - 100
def tail (y : X) := y 0 - front y

lemma continuous_χ : Continuous χ := continuous_rad.comp continuous_sp

variable {x y : X}

lemma χ_pos_sp (h : 0 < χ x) : sp x ≠ 0 := by
  intro hz
  rw [χ, hz, rad_zero] at h
  exact h.false

lemma smooth_χ (h : 0 < χ x) : ContDiffAt ℝ ∞ χ x :=
  (contDiffAt_rad (χ_pos_sp h)).comp x contDiff_sp.contDiffAt

lemma smooth_n (h : 0 < χ x) : ContDiffAt ℝ ∞ n x :=
  ((smooth_χ h).inv h.ne').smul contDiff_sp.contDiffAt

lemma continuous_front : Continuous front := continuous_χ.sub continuous_const

lemma smooth_front (h : 0 < χ y) : ContDiffAt ℝ ∞ front y :=
  (smooth_χ h).sub contDiffAt_const

lemma smooth_tail (h : 0 < χ y) : ContDiffAt ℝ ∞ tail y :=
  (contDiff_apply ℝ ℝ _).contDiffAt.sub (smooth_front h)

section
variable [Request] [Design] [Moment]

def offset (z : ℝ) := (z - r0) / r1
def plus (z : ℝ) := r0 + r1 * z

lemma plus_offset (z) : plus (offset z) = z := by
  rw [plus, offset, mul_div_cancel₀ _ r1_pos.ne', add_sub_cancel]

lemma offset_plus (z) : offset (plus z) = z := by
  rw [offset, plus, add_sub_cancel_left, mul_div_cancel_left₀ _ r1_pos.ne']

lemma offset_strict : StrictMono offset := fun _ _ h =>
  (div_lt_div_iff_of_pos_right r1_pos).mpr (sub_lt_sub_right h _)

lemma smooth_offset : ContDiff ℝ ∞ offset :=
  (contDiff_id.sub contDiff_const).div_const _

lemma smooth_plus : ContDiff ℝ ∞ plus :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

def τ (x : X) := offset (x 0)
def ρ (x : X) := offset (χ x)
def ret (x : X) := τ x - ρ x
def adv (x : X) := τ x + ρ x

lemma ret_eq (x) : ret x = u x / r1 := by
  rw [ret, τ, ρ, offset, offset, χ, u, ← sub_div, sub_sub_sub_cancel_right]

lemma u_eq (x) : u x = r1 * ret x := by
  rw [ret_eq, mul_div_cancel₀ _ r1_pos.ne']

lemma smooth_τ : ContDiff ℝ ∞ τ := smooth_offset.comp (contDiff_apply ..)

lemma continuous_ρ : Continuous ρ := smooth_offset.continuous.comp continuous_χ

lemma smooth_ρ (h : 0 < χ x) : ContDiffAt ℝ ∞ ρ x :=
  smooth_offset.comp_contDiffAt x (smooth_χ h)

lemma continuous_ret : Continuous ret := smooth_τ.continuous.sub continuous_ρ

lemma smooth_ret (h : 0 < χ x) : ContDiffAt ℝ ∞ ret x :=
  smooth_τ.contDiffAt.sub (smooth_ρ h)

lemma smooth_adv (h : 0 < χ x) : ContDiffAt ℝ ∞ adv x :=
  smooth_τ.contDiffAt.add (smooth_ρ h)

def U (k : ℝ) (x : X) := openUp k (ret x)

def forward (k : ℝ) (x : X) : X :=
  polar x (U k x + adv x) (100 + U k x)

def back (k : ℝ) (y : X) : X :=
  polar y (plus ((tail y + warp k (front y)) / 2))
    (plus ((tail y - warp k (front y)) / 2))

def Δ (k : ℝ) (x : X) := r1 * slope k (U k x)

lemma Δ_pos (k x) : 0 < Δ k x := mul_pos r1_pos (slope_pos ..)

lemma smooth_U (k) (h : 0 < χ x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => U z.1 z.2) (k, x) :=
  open_smooth.comp_contDiffAt _
    (contDiffAt_fst.prodMk ((smooth_ret h).comp (f := Prod.snd) (k, x) contDiffAt_snd))

lemma smooth_Δ (k) (h : 0 < χ x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => Δ z.1 z.2) (k, x) :=
  contDiffAt_const.mul (slope_smooth.comp_contDiffAt _ (contDiffAt_fst.prodMk (smooth_U k h)))

lemma smooth_forward (k) (h : 0 < χ x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => forward z.1 z.2) (k, x) :=
  ((smooth_U k h).add ((smooth_adv h).comp (f := Prod.snd) (k, x) contDiffAt_snd)).tx
    ((contDiffAt_const.add (smooth_U k h)).smul ((smooth_n h).comp (f := Prod.snd) (k, x) contDiffAt_snd))

lemma smooth_back (k) (h : 0 < χ y) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => back z.1 z.2) (k, y) :=
  have hf := warp_smooth.comp_contDiffAt (k, y)
    (contDiffAt_fst.prodMk ((smooth_front h).comp (f := Prod.snd) (k, y) contDiffAt_snd))
  have ht := (smooth_tail h).comp (f := Prod.snd) (k, y) contDiffAt_snd
  (smooth_plus.comp_contDiffAt _ ((ht.add hf).div_const _)).tx
    ((smooth_plus.comp_contDiffAt _ ((ht.sub hf).div_const _)).smul
      ((smooth_n h).comp (f := Prod.snd) (k, y) contDiffAt_snd))

/-- `Links k x y`: corresponding physical and opened-up points. -/
structure Links (k : ℝ) (x y : X) : Prop where
  here : 0 < χ x
  there : 0 < χ y
  dir : n x = n y
  first : U k x = front y
  last : adv x = tail y

lemma warp_U (k x) : warp k (U k x) = ret x := warp_open k _

lemma U_close (k x) : |ret x - U k x| ≤ 0.001 := by
  rw [← warp_U k x]; exact warp_close ..

namespace Links

variable {k : ℝ} (h : Links k x y)
include h

lemma retarded : ret x = warp k (front y) := by
  rw [← h.first, warp_U]

lemma stamp : y 0 = U k x + adv x := by
  rw [h.first, h.last, tail, add_sub_cancel]

lemma close : |ret x - front y| ≤ 0.001 := h.first ▸ U_close k x

lemma close_time : |2 * τ x - y 0| ≤ 0.001 := by
  have e : 2 * τ x - y 0 = ret x - front y := by
    rw [h.stamp, h.first, ret, adv]; ring
  rw [e]; exact h.close

lemma go : forward k x = y := by
  rw [forward, polar, h.dir, ← h.stamp, h.first, front, add_sub_cancel, recover_sp h.there,
    tx_sp]

lemma come : back k y = x := by
  rw [back, polar, ← h.dir, ← h.last, ← h.retarded, show (adv x + ret x) / 2 = τ x by
    rw [adv, ret]; ring, show (adv x - ret x) / 2 = ρ x by rw [adv, ret]; ring]
  rw [τ, ρ, plus_offset, plus_offset, recover_sp h.here, tx_sp]

end Links

def wide : Set X := {x | |τ x| < 4 ∧ |ret x| < 80}

def ringBox : Set X := {y | |y 0| < 5 ∧ |front y| < 60}

lemma wide_open : IsOpen wide :=
  (isOpen_lt smooth_τ.continuous.abs continuous_const).inter
    (isOpen_lt continuous_ret.abs continuous_const)

omit [Request] [Design] [Moment] in
lemma ringBox_open : IsOpen ringBox :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt continuous_front.abs continuous_const)

lemma wide_rad (h : x ∈ wide) : |ρ x| < 84 := by
  change |τ x| < 4 ∧ |τ x - ρ x| < 80 at h
  rlinear [h]

def Spaced : Prop := 100 * r1 < r0

lemma pos_plus (hg : Spaced) {z : ℝ} (h : -100 ≤ z) : 0 < plus z := by
  rw [plus]
  linarith only [show 100 * r1 < r0 from hg, mul_le_mul_of_nonneg_left h r1_pos.le]

lemma wide_pos (hg : Spaced) (h : x ∈ wide) : 0 < χ x := by
  have := pos_plus hg (z := ρ x) (by rlinear [wide_rad h])
  rwa [ρ, plus_offset] at this

lemma links_wide (hg : Spaced) (k) (h : x ∈ wide) :
    Links k x (forward k x) := by
  have hr : 0 < 100 + U k x := by rlinear [U_close k x, h.2]
  have hx := wide_pos hg h
  rw [forward]
  obtain ⟨ht, he, hn⟩ := polar_coords hx (U k x + adv x) hr
  exact ⟨hx, he.symm ▸ hr, hn.symm, by rw [front, he]; ring, by rw [tail, ht, front, he]; ring⟩

omit [Request] [Design] [Moment] in
lemma ringBox_pos (h : y ∈ ringBox) : 0 < χ y := by
  rlinear [show |χ y - 100| < 60 from h.2]

lemma links_of_bounds (hg : Spaced) (k) (ht : |y 0| ≤ 10) (hf : |front y| ≤ 85) :
    Links k (back k y) y := by
  have hy : 0 < χ y := by unfold front at hf; rlinear [hf]
  have hr := pos_plus hg (z := (tail y - warp k (front y)) / 2) (by
    rw [tail]; rlinear [ht, hf, warp_close k (front y)])
  obtain ⟨ht, he, hn⟩ := polar_coords hy (plus ((tail y + warp k (front y)) / 2)) hr
  rw [back]
  refine ⟨he.symm ▸ hr, hy, hn, ?_, ?_⟩
  · rw [U, ret, τ, ρ, ht, he, offset_plus, offset_plus]
    refine Eq.trans (congrArg (openUp k) ?_) (open_warp k (front y))
    ring
  · rw [adv, τ, ρ, ht, he, offset_plus, offset_plus]
    ring

lemma links_box (hg : Spaced) (k) (h : y ∈ ringBox) :
    Links k (back k y) y :=
  links_of_bounds hg k (by rlinear [h.1]) (by rlinear [h.2])

lemma back_wide (hg : Spaced) (k) (h : y ∈ ringBox) : back k y ∈ wide :=
  have a := links_box hg k h
  ⟨by rlinear [h.1, a.close_time], by rlinear [h.2, a.close]⟩

end

/-! ## The differentials -/

open Energy

def clk : X := unit 0

lemma dot_unit (v : X) (i) : v ⬝ᵥ unit i = v i := by
  rw [unit, dotProduct_single, mul_one]

lemma dot_clk (v : X) : v ⬝ᵥ clk = v 0 := dot_unit v _

lemma clk_dot (v : X) : clk ⬝ᵥ v = v 0 := (dotProduct_comm ..).trans (dot_clk v)

lemma clk_0 : clk 0 = 1 := by simp [clk, unit]

lemma grad_clock (x : X) : grad (fun y : X => y 0) x = clk := by
  ext i
  have e := pd_clm (x := x) (i := i) (ContinuousLinearMap.proj (R := ℝ) 0 : X →L[ℝ] ℝ)
  refine e.trans ?_
  change unit i 0 = _
  rw [← clk_dot (unit i), dot_unit]

def axis (x : X) : X := tx 0 (n x)
def radial (x z : X) := axis x ⬝ᵥ z
def tan (x z : X) := z - z 0 • clk - radial x z • axis x

lemma axis_0 (x) : axis x 0 = 0 := rfl

lemma axis_succ (x) (j : Fin 3) : axis x j.succ = n x j := tx_succ ..

lemma axis_dot (x z) : axis x ⬝ᵥ z = n x ⬝ᵥ sp z := by
  rw [dotProduct, Fin.sum_univ_succ, axis_0, zero_mul, zero_add]
  simp only [axis_succ]; rfl

lemma axis_unit (h : 0 < χ x) : axis x ⬝ᵥ axis x = 1 := by
  rw [axis_dot, axis, sp_tx, rad_eq_one.mp (unit_n h)]

lemma tan_0 (x z) : tan x z 0 = 0 := by
  simp [tan, clk_0, axis_0]

lemma axis_tan (h : 0 < χ x) (z) : axis x ⬝ᵥ tan x z = 0 := by
  rw [tan, dotProduct_sub, dotProduct_sub, dotProduct_smul, dot_clk, axis_0, smul_zero,
    dotProduct_smul, axis_unit h, sub_zero, smul_eq_mul, mul_one, radial, sub_self]

lemma dot_tan (x v z) :
    v ⬝ᵥ tan x z = v ⬝ᵥ z - v 0 * z 0 - radial x v * radial x z := by
  rw [tan, dotProduct_sub, dotProduct_sub, dotProduct_smul, dot_clk, dotProduct_smul,
    dotProduct_comm v (axis x)]
  simp only [radial, smul_eq_mul]
  ring

lemma tan_swap (x v z) : tan x v ⬝ᵥ z = v ⬝ᵥ tan x z := by
  rw [dotProduct_comm, dot_tan, dot_tan, dotProduct_comm]
  ring

lemma smooth_axis (h : 0 < χ x) : ContDiffAt ℝ ∞ axis x :=
  contDiffAt_const.tx (smooth_n h)

lemma grad_χ (h : 0 < χ x) : grad χ x = axis x := by
  ext i
  have hn := χ_pos_sp h
  refine (pd_comp (f := sp) (differentiableAt_rad hn) (spCLM 3).differentiableAt).trans ?_
  rw [fderiv_rad hn, pd_sp]
  exact (axis_dot x (unit i)).symm.trans (dot_unit ..)

lemma polar_eq (x : X) : χ x • axis x = x - x 0 • clk := by
  funext i
  cases i using Fin.cases
  · simp [axis_0, clk_0]
  · rename_i j
    simp only [Pi.smul_apply, axis_succ, Pi.sub_apply, clk, unit,
      Pi.single_eq_of_ne (Fin.succ_ne_zero j), smul_zero, sub_zero]
    exact congrFun (rad_smul_dir (sp x)) j

lemma diff_clock (x : X) : DifferentiableAt ℝ (fun y : X => y 0) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) 0).differentiableAt

lemma diff_axis (h : 0 < χ x) : DifferentiableAt ℝ axis x :=
  (smooth_axis h).differentiableAt (by simp)

lemma pd_axis (h : 0 < χ x) (i) : pd i axis x = (χ x)⁻¹ • tan x (unit i) := by
  have e := congrArg (fun f => pd i f x) (funext polar_eq)
  change pd i (χ • axis) x = pd i (id - (fun y : X => y 0) • (fun _ => clk)) x at e
  rw [pd_smul ((smooth_χ h).differentiableAt (by simp)) (diff_axis h),
      pd_sub differentiableAt_id ((diff_clock x).smul (differentiableAt_const clk)),
      pd_id, pd_smul (diff_clock x) (differentiableAt_const clk), pd_const] at e
  rw [← grad, grad_χ h] at e
  have hc : pd i (fun y : X => y 0) x = unit i 0 := by
    rw [← grad, grad_clock, ← dot_unit clk i, clk_dot]
  rw [hc, smul_zero, add_zero, add_comm (_ • axis x), ← unit] at e
  rw [tan, radial, dot_unit, ← e, add_sub_cancel_right, inv_smul_smul₀ h.ne']

lemma pd_radial (h : 0 < χ x) (i z) :
    pd i (fun y => radial y z) x = (χ x)⁻¹ * tan x z i := by
  rw [show (fun y => radial y z) = (fun y => axis y ⬝ᵥ z) from rfl,
    pd_dotProduct (diff_axis h) (differentiableAt_const z), pd_const, dotProduct_zero, add_zero,
    pd_axis h, smul_dotProduct, tan_swap, dotProduct_comm, dot_unit, smul_eq_mul]

lemma grad_n (h : 0 < χ x) (j : Fin 3) :
    grad (fun y => n y j) x = (χ x)⁻¹ • tan x (unit j.succ) := by
  rw [show (fun y => n y j) = (fun y => radial y (unit j.succ)) by
    funext y; rw [radial, dot_unit, axis_succ]]
  exact funext fun i => pd_radial h i _

lemma axis_symm (h : 0 < χ x) : (Energy.jac axis x).IsSymm := by
  ext i j
  change pd j axis x i = pd i axis x j
  rw [pd_axis h, pd_axis h, Pi.smul_apply, Pi.smul_apply,
    ← dot_unit (tan x (unit j)), tan_swap, dotProduct_comm, dot_unit]

def minus (x : X) : X := clk - axis x
def plusVec (x : X) : X := clk + axis x

section
variable [Request] [Design] [Moment]

def dv (x : X) : X := r1⁻¹ • plusVec x
def dU (k : ℝ) (x : X) : X := (Δ k x)⁻¹ • minus x

lemma deriv_offset (z) : HasDerivAt offset r1⁻¹ z := by
  simpa only [one_div] using! (((hasDerivAt_id' z).sub_const r0).div_const r1)

lemma grad_τ (x) : grad τ x = r1⁻¹ • clk := by
  refine (grad_comp_deriv (deriv_offset _).differentiableAt (diff_clock x)).trans ?_
  rw [(deriv_offset _).deriv, grad_clock]

lemma grad_ρ (h : 0 < χ x) : grad ρ x = r1⁻¹ • axis x := by
  refine (grad_comp_deriv (deriv_offset _).differentiableAt
    ((smooth_χ h).differentiableAt (by simp))).trans ?_
  rw [(deriv_offset _).deriv, grad_χ h]

lemma grad_adv (h : 0 < χ x) : grad adv x = dv x := by
  refine (grad_add (smooth_τ.differentiable (by simp) _)
    ((smooth_ρ h).differentiableAt (by simp))).trans ?_
  rw [grad_τ, grad_ρ h, ← smul_add]
  rfl

lemma grad_ret (h : 0 < χ x) : grad ret x = r1⁻¹ • minus x := by
  have e : grad ret x = grad τ x - grad ρ x :=
    funext fun _ => pd_sub (smooth_τ.differentiable (by simp) _)
      ((smooth_ρ h).differentiableAt (by simp))
  rw [e, grad_τ, grad_ρ h, ← smul_sub, minus]

lemma grad_U (k) (h : 0 < χ x) : grad (U k) x = dU k x := by
  refine (grad_comp_deriv (open_deriv k _).differentiableAt
    ((smooth_ret h).differentiableAt (by simp))).trans ?_
  rw [(open_deriv ..).deriv, grad_ret h, dU, Δ, mul_inv_rev, smul_smul, U]

lemma diff_U (k) (h : 0 < χ x) : DifferentiableAt ℝ (U k) x :=
  (open_deriv k _).differentiableAt.comp _ ((smooth_ret h).differentiableAt (by simp))

lemma time_row (k) (h : 0 < χ x) :
    row (forward k) x 0 = dU k x + dv x :=
  (grad_add (diff_U k h) ((smooth_adv h).differentiableAt (by simp))).trans
    (congrArg₂ (· + ·) (grad_U k h) (grad_adv h))

lemma space_row (k) (h : 0 < χ x) (j : Fin 3) :
    row (forward k) x j.succ = n x j • dU k x +
      ((100 + U k x) * (χ x)⁻¹) • tan x (unit j.succ) := by
  have hc := diff_U k h
  have hn := differentiableAt_pi.mp ((smooth_n h).differentiableAt (by simp)) j
  rw [row, show (fun y => forward k y j.succ) =
    (fun y => 100 + U k y) * (fun y => n y j) by funext y; rw [forward, polar, tx_succ]; rfl]
  ext i
  rw [grad, pd_mul (hc.const_add 100) hn, ← grad, grad_add (differentiableAt_const 100) hc,
    grad_const, zero_add, grad_U k h, ← grad, grad_n h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Request] [Design] [Moment] in
lemma smooth_slope (k : ℝ) : ContDiff ℝ ∞ (slope k) :=
  slope_smooth.comp (contDiff_const.prodMk contDiff_id)

def tilt (k v : ℝ) : ℝ := deriv (slope k) v / slope k v

lemma grad_Δ (k) (h : 0 < χ x) :
    grad (Δ k) x = (Δ k x * tilt k (U k x)) • dU k x := by
  refine (grad_const_smul r1 (fun y => slope k (U k y)) x).trans ?_
  rw [grad_comp_deriv ((smooth_slope k).differentiable (by simp) _) (diff_U k h),
    grad_U k h, smul_smul, Δ, tilt, mul_assoc, mul_div_cancel₀ _ (slope_pos ..).ne']

end

/-! ## Wave coframe

Write `Y` for the multiplier and `coframe` for the encoding of covectors.
They balance several disparate scales to get a nondegenerate limiting
energy, and handle an otherwise large term from differentiation of the
squash.

We give the principal formula on Minkowski space; the small errors
for our inverse metric will be estimated directly. We also give
a formula for differentiating the coframe.
-/

open _root_.Matrix

def toOp : (I → X) →L[ℝ] X →L[ℝ] X :=
  lin₂ (fun c z => ∑ i, z i • c i)
    (by intros; simp only [Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => smul_comm ..)
    (by intros; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum])

lemma toOp_unit (D : X →L[ℝ] X) : toOp (fun i => D (unit i)) = D := by
  refine ContinuousLinearMap.ext fun z => ?_
  change ∑ i, z i • D (unit i) = _
  simp_rw [← map_smul]
  rw [← map_sum, expand]

lemma smooth_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E → X →L[ℝ] X} {p : E}
    (h : ∀ z, ContDiffAt ℝ ∞ (fun y => D y z) p) :
    ContDiffAt ℝ ∞ D p := by
  have e : toOp ∘ (fun y i => D y (unit i)) = D := funext fun _ => toOp_unit _
  rw [← e]
  exact toOp.contDiff.comp_contDiffAt _ (contDiffAt_pi.mpr fun _ => h _)

lemma minus_0 (x) : minus x 0 = 1 := by simp [minus, clk_0, axis_0]
lemma plus_0 (x) : plusVec x 0 = 1 := by simp [plusVec, clk_0, axis_0]

section
variable (hx : 0 < χ x)
include hx

lemma axis_minus : axis x ⬝ᵥ minus x = -1 := by
  rw [minus, dotProduct_sub, dot_clk, axis_0, axis_unit hx, zero_sub]

lemma axis_plus : axis x ⬝ᵥ plusVec x = 1 := by
  rw [plusVec, dotProduct_add, dot_clk, axis_0, axis_unit hx, zero_add]

lemma minus_norm : minus x ⬝ᵥ minus x = 2 := by
  nth_rw 1 [minus]
  rw [sub_dotProduct, clk_dot, minus_0, axis_minus hx]
  norm_num

lemma plus_norm : plusVec x ⬝ᵥ plusVec x = 2 := by
  nth_rw 1 [plusVec]
  rw [add_dotProduct, clk_dot, plus_0, axis_plus hx]
  norm_num

lemma minus_plus : minus x ⬝ᵥ plusVec x = 0 := by
  rw [minus, sub_dotProduct, clk_dot, plus_0, axis_plus hx, sub_self]

lemma plus_minus : plusVec x ⬝ᵥ minus x = 0 :=
  (dotProduct_comm ..).trans (minus_plus hx)

lemma minus_tan (z) : minus x ⬝ᵥ tan x z = 0 := by
  rw [minus, sub_dotProduct, clk_dot, tan_0, axis_tan hx, sub_self]

lemma plus_tan (z) : plusVec x ⬝ᵥ tan x z = 0 := by
  rw [plusVec, add_dotProduct, clk_dot, tan_0, axis_tan hx, zero_add]

lemma tan_tan (z) : tan x (tan x z) = tan x z := by
  rw [tan, radial, axis_tan hx, tan_0, zero_smul, zero_smul, sub_zero, sub_zero]

end

lemma eta_act (z : X) : eta 4 *ᵥ z = z - (2 * z 0) • clk := by
  ext i
  rw [eta_mulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i e; subst i; rw [clk_0]; ring
  · rename_i e; simp [clk, unit, Pi.single_eq_of_ne e]

lemma eta_swap (v w : X) : v ⬝ᵥ eta 4 *ᵥ w = (eta 4 *ᵥ v) ⬝ᵥ w := by
  rw [eta_act, eta_act, dotProduct_sub, dotProduct_smul, sub_dotProduct,
    smul_dotProduct, dot_clk, clk_dot, smul_eq_mul, smul_eq_mul]
  ring

lemma eta_minus (x) : eta 4 *ᵥ minus x = -plusVec x := by
  rw [eta_act, minus_0, minus, plusVec]
  module

lemma eta_plus (x) : eta 4 *ᵥ plusVec x = -minus x := by
  rw [eta_act, plus_0, minus, plusVec]
  module

lemma eta_tan (x z) : eta 4 *ᵥ tan x z = tan x z := by
  rw [eta_act, tan_0, mul_zero, zero_smul, sub_zero]

section
variable [Request] [Design] [Moment]

def weight (k : ℝ) (x : X) := Δ k x * r1
def size (k : ℝ) (x : X) := √(weight k x)

lemma weight_pos (k x) : 0 < weight k x := mul_pos (Δ_pos ..) r1_pos
lemma size_pos (k x) : 0 < size k x := Real.sqrt_pos_of_pos (weight_pos ..)
lemma size_sq (k x) : size k x ^ 2 = weight k x := Real.sq_sqrt (weight_pos ..).le

def Y (k : ℝ) (x : X) : X :=
  (h^2 * Δ k x / 2) • minus x + (r1 / 2) • plusVec x

def coframe (k : ℝ) (x : X) : X →L[ℝ] X :=
  lin (fun z => (z 0 / (2*h)) • (Δ k x)⁻¹ • minus x +
      (2*r1)⁻¹ • radial x z • plusVec x + (size k x)⁻¹ • tan x z)
    (by
      intro v t w
      simp only [tan, radial, Pi.add_apply, Pi.smul_apply,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      module)

lemma coframe_apply (k x z) :
    coframe k x z = (z 0 / (2*h)) • (Δ k x)⁻¹ • minus x +
      (2*r1)⁻¹ • radial x z • plusVec x + (size k x)⁻¹ • tan x z := rfl

lemma Y_pos (k x) : 0 < Y k x 0 := by
  rw [Y, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, minus_0, plus_0, smul_eq_mul, smul_eq_mul]
  have := h_pos
  have := r1_pos
  have := Δ_pos k x
  positivity

section
variable (hx : 0 < χ x) (k : ℝ)
include hx

lemma Y_minus : Y k x ⬝ᵥ minus x = h^2 * Δ k x := by
  rw [Y, add_dotProduct, smul_dotProduct, smul_dotProduct, minus_norm hx,
    plus_minus hx, smul_zero, add_zero, smul_eq_mul]; ring

lemma Y_plus : Y k x ⬝ᵥ plusVec x = r1 := by
  rw [Y, add_dotProduct, smul_dotProduct, smul_dotProduct, minus_plus hx,
    plus_norm hx, smul_zero, zero_add, smul_eq_mul]; ring

lemma Y_tan (z) : Y k x ⬝ᵥ tan x z = 0 := by
  rw [Y, add_dotProduct, smul_dotProduct, smul_dotProduct, minus_tan hx,
    plus_tan hx, smul_zero, smul_zero, zero_add]

lemma Y_dU : Y k x ⬝ᵥ dU k x = h^2 := by
  rw [dU, dotProduct_smul, Y_minus hx, smul_eq_mul]; field_simp [(Δ_pos ..).ne']

lemma Y_dv : Y k x ⬝ᵥ dv x = 1 := by
  rw [dv, dotProduct_smul, Y_plus hx, smul_eq_mul, inv_mul_cancel₀ r1_pos.ne']

lemma Y_coframe (z) : Y k x ⬝ᵥ coframe k x z = (h * z 0 + radial x z) / 2 := by
  simp only [coframe_apply, dotProduct_add, dotProduct_smul, Y_minus hx, Y_plus hx,
    Y_tan hx, smul_eq_mul]
  field_simp [r1_pos.ne', h_pos.ne', (Δ_pos ..).ne']
  ring

lemma minus_coframe (z) : minus x ⬝ᵥ coframe k x z = z 0 / h / Δ k x := by
  simp only [coframe_apply, dotProduct_add, dotProduct_smul, minus_norm hx, minus_plus hx,
    minus_tan hx, smul_eq_mul]
  ring

lemma plus_coframe (z) : plusVec x ⬝ᵥ coframe k x z = radial x z / r1 := by
  simp only [coframe_apply, dotProduct_add, dotProduct_smul, plus_minus hx, plus_norm hx,
    plus_tan hx, smul_eq_mul]
  ring

lemma tan_coframe (v z) :
    tan x v ⬝ᵥ coframe k x z = (size k x)⁻¹ * (v ⬝ᵥ tan x z) := by
  have em : tan x v ⬝ᵥ minus x = 0 := (dotProduct_comm ..).trans (minus_tan hx v)
  have ep : tan x v ⬝ᵥ plusVec x = 0 := (dotProduct_comm ..).trans (plus_tan hx v)
  simp only [coframe_apply, dotProduct_add, dotProduct_smul, em, ep, smul_zero, zero_add]
  rw [tan_swap, tan_tan hx, smul_eq_mul]

lemma mink_minus (z) : minus x ⬝ᵥ eta 4 *ᵥ coframe k x z = -(radial x z / r1) := by
  rw [eta_swap, eta_minus, neg_dotProduct, plus_coframe hx]

lemma mink_plus (z) : plusVec x ⬝ᵥ eta 4 *ᵥ coframe k x z = -(z 0 / h / Δ k x) := by
  rw [eta_swap, eta_plus, neg_dotProduct, minus_coframe hx]

lemma mink_tan (v z) :
    tan x v ⬝ᵥ eta 4 *ᵥ coframe k x z = (size k x)⁻¹ * (v ⬝ᵥ tan x z) := by
  rw [eta_swap, eta_tan, tan_coframe hx]

lemma mink_coframe (v z) :
    weight k x * (coframe k x v ⬝ᵥ eta 4 *ᵥ coframe k x z) =
      (v ⬝ᵥ tan x z) - (v 0 * radial x z + z 0 * radial x v) / (2*h) := by
  rw [coframe_apply k x v]
  simp only [add_dotProduct, smul_dotProduct, mink_minus hx, mink_plus hx, mink_tan hx,
    smul_eq_mul]
  rw [← mul_assoc (size _ _)⁻¹, ← sq, inv_pow, size_sq, weight]
  field_simp [(Δ_pos ..).ne', h_pos.ne', r1_pos.ne']
  ring

lemma mink_front (z) :
    weight k x * (dU k x ⬝ᵥ eta 4 *ᵥ coframe k x z) = -radial x z := by
  rw [dU, smul_dotProduct, mink_minus hx, smul_eq_mul, weight]
  field_simp [(Δ_pos ..).ne', r1_pos.ne']

lemma mink_tail (z) :
    weight k x * (dv x ⬝ᵥ eta 4 *ᵥ coframe k x z) = -(z 0 / h) := by
  rw [dv, smul_dotProduct, mink_plus hx, smul_eq_mul, weight]
  field_simp [(Δ_pos ..).ne', r1_pos.ne']

end

def mark (k : ℝ) (x : X) (g : M4) (ξ v z : X) : ℝ :=
  symbol (weight k x) g (Y k x) ξ (coframe k x v) (coframe k x z)

lemma mark_apply (k : ℝ) (x : X) (g : M4) (ξ v z : X) :
    mark k x g ξ v z =
      (Y k x ⬝ᵥ ξ) * (weight k x * (coframe k x z ⬝ᵥ g *ᵥ coframe k x v)) -
      (Y k x ⬝ᵥ coframe k x z) * (weight k x * (ξ ⬝ᵥ g *ᵥ coframe k x v)) -
      (Y k x ⬝ᵥ coframe k x v) * (weight k x * (ξ ⬝ᵥ g *ᵥ coframe k x z)) := by
  rw [mark, symbol_apply]; ring

lemma mark_add (k : ℝ) (x : X) (g : M4) (ξ ζ v z : X) :
    mark k x g (ξ + ζ) v z = mark k x g ξ v z + mark k x g ζ v z := symbol_add ..

lemma mark_smul (k : ℝ) (x : X) (g : M4) (t : ℝ) (ξ v z : X) :
    mark k x g (t • ξ) v z = t * mark k x g ξ v z := symbol_smul ..

lemma mark_split (k : ℝ) (x : X) (g : M4) (c : ℝ) (ξ v z : X) :
    c * mark k x g ξ v z =
      mark k x (eta 4) ξ v z + mark k x (c • g - eta 4) ξ v z := by
  simp only [mark_apply, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

lemma mark_front (hx : 0 < χ x) (k v z) :
    mark k x (eta 4) (dU k x) v z =
      radial x v * radial x z + h^2 * (v ⬝ᵥ tan x z) := by
  rw [mark_apply, Y_dU hx, Y_coframe hx, Y_coframe hx, mink_coframe hx, mink_front hx,
    mink_front hx, dotProduct_comm z, tan_swap]
  field_simp [h_pos.ne']
  ring

lemma mark_tail (hx : 0 < χ x) (k v z) :
    mark k x (eta 4) (dv x) v z = v ⬝ᵥ z - radial x v * radial x z := by
  rw [mark_apply, Y_dv hx, Y_coframe hx, Y_coframe hx, mink_coframe hx, mink_tail hx,
    mink_tail hx, dot_tan, dotProduct_comm z]
  field_simp [h_pos.ne']
  ring

/-! ### Differentiating the coframe -/

lemma smooth_size (k) (hx : 0 < χ x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => size z.1 z.2) (k, x) :=
  ((smooth_Δ k hx).mul contDiffAt_const).sqrt (weight_pos k x).ne'

lemma smooth_Y (k) (hx : 0 < χ x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => Y z.1 z.2) (k, x) := by
  have ha := (smooth_axis hx).comp (k, x) (f := Prod.snd) contDiffAt_snd
  exact (((contDiffAt_const.mul (smooth_Δ k hx)).div_const _).smul
    (contDiffAt_const.sub ha)).add
    ((contDiffAt_const (c := r1 / 2)).smul (contDiffAt_const.add ha))

lemma smooth_coframe (k) (hx : 0 < χ x) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => coframe z.1 z.2) (k, x) := by
  apply smooth_op
  intro v
  have ha := (smooth_axis hx).comp (k, x) (f := Prod.snd) contDiffAt_snd
  have hr := ha.dotProduct (contDiffAt_const (c := v))
  simp only [coframe_apply, tan, radial, minus, plusVec]
  exact (((contDiffAt_const (c := v 0 / (2*h))).smul (((smooth_Δ k hx).inv (Δ_pos ..).ne').smul
    (contDiffAt_const.sub ha))).add ((contDiffAt_const (c := (2*r1)⁻¹)).smul
      (hr.smul (contDiffAt_const.add ha)))).add
    (((smooth_size k hx).inv (size_pos ..).ne').smul (contDiffAt_const.sub (hr.smul ha)))

section
variable (hx : 0 < χ x) (k : ℝ)
include hx

lemma diff_Δ : DifferentiableAt ℝ (Δ k) x :=
  ((smooth_Δ k hx).differentiableAt (by simp)).comp x
    (f := fun y => (k, y)) ((differentiableAt_const k).prodMk differentiableAt_id)

lemma diff_size : DifferentiableAt ℝ (size k) x :=
  ((smooth_size k hx).differentiableAt (by simp)).comp x
    (f := fun y => (k, y)) ((differentiableAt_const k).prodMk differentiableAt_id)

lemma pd_Δ_inv (i) :
    pd i (Δ k)⁻¹ x = -tilt k (U k x) * dU k x i * (Δ k x)⁻¹ := by
  have e := grad_comp_deriv (hasDerivAt_inv (Δ_pos k x).ne').differentiableAt (diff_Δ hx k)
  rw [(hasDerivAt_inv (Δ_pos k x).ne').deriv, grad_Δ k hx] at e
  refine (congrFun e i).trans ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [(Δ_pos k x).ne']

lemma pd_size_inv (i) :
    pd i (size k)⁻¹ x = -tilt k (U k x) * dU k x i * (size k x)⁻¹ / 2 := by
  have e (y) : (size k y)⁻¹ * (size k y)⁻¹ = r1⁻¹ * (Δ k y)⁻¹ := by
    rw [← sq, inv_pow, size_sq, weight, _root_.mul_inv_rev]
  have ee := congrArg (fun f => pd i f x) (funext e)
  change pd i ((size k)⁻¹ * (size k)⁻¹) x = pd i (r1⁻¹ • (Δ k)⁻¹) x at ee
  have hd : DifferentiableAt ℝ (size k)⁻¹ x := (diff_size hx k).inv (size_pos ..).ne'
  rw [pd_mul hd hd, pd_const_smul, pd_Δ_inv hx, smul_eq_mul, Pi.inv_apply] at ee
  apply mul_right_cancel₀ (inv_ne_zero (size_pos k x).ne')
  linear_combination ee / 2 + tilt k (U k x) * dU k x i / 2 * e x

end

-- Portion of velocity affected by the independent variable warp.

def dragged (x z : X) : X := z 0 • clk + (2 : ℝ)⁻¹ • tan x z

def slide (k : ℝ) (x : X) : X :=
  (2*r1)⁻¹ • plusVec x - (size k x)⁻¹ • axis x

def curvature (k : ℝ) (x z : X) : ℝ :=
  -(z 0 / (2*h)) * (Δ k x)⁻¹ + (2*r1)⁻¹ * radial x z - (size k x)⁻¹ * radial x z

section
omit [Request] [Design] [Moment]

lemma dragged_0 (x z) : dragged x z 0 = z 0 := by
  simp [dragged, clk_0, tan_0]

lemma radial_dragged (hx : 0 < χ x) (z) : radial x (dragged x z) = 0 := by
  rw [radial, dragged, dotProduct_add, dotProduct_smul, dot_clk, axis_0, dotProduct_smul,
    axis_tan hx, smul_zero, smul_zero, zero_add]

lemma tan_dragged (hx : 0 < χ x) (z) :
    tan x (dragged x z) = (2 : ℝ)⁻¹ • tan x z := by
  rw [tan, radial_dragged hx, dragged_0, zero_smul, sub_zero, dragged, add_sub_cancel_left]

end

section
variable (hx : 0 < χ x) (k : ℝ)
include hx

lemma coframe_dragged (z) :
    coframe k x (dragged x z) =
      (z 0 / (2*h)) • (Δ k x)⁻¹ • minus x +
        (size k x)⁻¹ • (2 : ℝ)⁻¹ • tan x z := by
  rw [coframe_apply, dragged_0, radial_dragged hx, tan_dragged hx, zero_smul, smul_zero,
    add_zero]

lemma coframe_tan (z) : coframe k x (tan x z) = (size k x)⁻¹ • tan x z := by
  rw [coframe_apply, tan_0, zero_div, zero_smul, zero_add, radial, axis_tan hx, zero_smul,
    smul_zero, zero_add, tan_tan hx]

lemma pd_coframe (i z) :
    pd i (fun y => coframe k y z) x =
      (-tilt k (U k x) * dU k x i) • coframe k x (dragged x z) +
      curvature k x z • pd i axis x + ((χ x)⁻¹ * tan x z i) • slide k x := by
  let r y := radial y z
  let t y := tan y z
  have ha := diff_axis hx
  have hc : DifferentiableAt ℝ (fun _ => clk) x := differentiableAt_const _
  have hm : DifferentiableAt ℝ minus x := hc.sub ha
  have hp : DifferentiableAt ℝ plusVec x := hc.add ha
  have hr : DifferentiableAt ℝ r x := ha.dotProduct (differentiableAt_const z)
  have ht : DifferentiableAt ℝ t x := (differentiableAt_const _).sub (hr.smul ha)
  have hd : DifferentiableAt ℝ (Δ k)⁻¹ x := (diff_Δ hx k).inv (Δ_pos ..).ne'
  have hs : DifferentiableAt ℝ (size k)⁻¹ x := (diff_size hx k).inv (size_pos ..).ne'
  have em : pd i minus x = -pd i axis x :=
    (pd_sub hc ha).trans (by rw [pd_const, zero_sub])
  have ep : pd i plusVec x = pd i axis x :=
    (pd_add hc ha).trans (by rw [pd_const, zero_add])
  have et : pd i t x = -(pd i r x • axis x + r x • pd i axis x) :=
    (pd_sub (differentiableAt_const _) (hr.smul ha)).trans
      (by rw [pd_const, zero_sub, pd_smul hr ha])
  change pd i ((z 0 / (2*h)) • ((Δ k)⁻¹ • minus) + (2*r1)⁻¹ • (r • plusVec) +
    (size k)⁻¹ • t) x = _
  have h₁ := (hd.smul hm).const_smul (z 0 / (2*h))
  have h₂ := (hr.smul hp).const_smul (2*r1)⁻¹
  rw [pd_add (h₁.add h₂) (hs.smul ht), pd_add h₁ h₂]
  rw [pd_const_smul, pd_const_smul, pd_smul hd hm, pd_smul hr hp, pd_smul hs ht,
    pd_Δ_inv hx, em, ep, et, pd_size_inv hx, coframe_dragged hx, curvature, slide,
    Pi.inv_apply, Pi.inv_apply]
  dsimp only [r, t]
  rw [pd_radial hx]
  module

end

def bend (k : ℝ) (x z : X) : M4 :=
  curvature k x z • Energy.jac axis x +
    (χ x)⁻¹ • (vecMulVec (tan x z) (slide k x) + vecMulVec (slide k x) (tan x z))

lemma bend_symm (hx : 0 < χ x) (k z) : (bend k x z).IsSymm := by
  apply ((axis_symm hx).smul _).add
  apply IsSymm.smul
  rw [Matrix.IsSymm, transpose_add, transpose_vecMulVec, transpose_vecMulVec]
  exact add_comm ..

lemma connection_formula (hx : 0 < χ x) (k z) :
    connection (coframe k) x z =
      -tilt k (U k x) • vecMulVec (dU k x) (coframe k x (dragged x z)) -
      (χ x)⁻¹ • vecMulVec (size k x • slide k x) (coframe k x (tan x z)) + bend k x z := by
  rw [coframe_tan hx, smul_vecMulVec, vecMulVec_smul,
    smul_inv_smul₀ (size_pos k x).ne', bend]
  ext i j
  simp only [connection, Energy.jac, of_apply, grad, pd_coframe hx, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma slide_formula (k x) :
    size k x • slide k x =
      (Δ k x / 2) • dU k x + ((size k x - r1) / 2) • dv x := by
  have h₁ : size k x • slide k x = (size k x / 2) • dv x - axis x := by
    rw [slide, smul_sub, smul_inv_smul₀ (size_pos ..).ne', dv]
    module
  rw [h₁, sub_div, sub_smul, show r1 / 2 = 2⁻¹ * r1 by ring,
    show Δ k x / 2 = 2⁻¹ * Δ k x by ring, mul_smul, mul_smul, dU, dv,
    smul_inv_smul₀ (Δ_pos ..).ne', smul_inv_smul₀ r1_pos.ne', minus, plusVec]
  module

lemma op_connection (hx : 0 < χ x) (k g v z) :
    Energy.op (weight k x) g (Y k x) (coframe k x v) (connection (coframe k) x z) =
      -tilt k (U k x) * mark k x g (dU k x) v (dragged x z) -
      (χ x)⁻¹ * ((Δ k x / 2) * mark k x g (dU k x) v (tan x z) +
        ((size k x - r1) / 2) * mark k x g (dv x) v (tan x z)) -
      weight k x * ((h * v 0 + radial x v) / 2 * trace₂ (F := ℝ) g (bend k x z)) := by
  rw [connection_formula hx, map_add, map_sub, map_smul, map_smul, op_tensor, op_tensor,
    ← mark, ← mark, slide_formula, mark_add, mark_smul, mark_smul,
    op_apply, (bend_symm hx k z).eq, sub_self, zero_mulVec, dotProduct_zero, zero_sub,
    mul_neg, Y_coframe hx]
  rfl

end

/-! ## Dust rays

All rays point nearly along the same incoming characteristic, but
span. Their dual has a modest loss.
-/

def perturb (i : I) : X := if i = 0 then 0 else unit i

lemma perturb_0 (i) : perturb i 0 = 0 := by
  unfold perturb
  split
  · rfl
  · rename_i hi; rw [unit, Pi.single_eq_of_ne (Ne.symm hi)]

lemma axis_perturb (x i) : axis x ⬝ᵥ perturb i = axis x i := by
  unfold perturb
  split
  · rename_i hi; rw [dotProduct_zero, hi, axis_0]
  · exact dot_unit ..

def countAll : X →L[ℝ] ℝ :=
  lin (fun v => ∑ i, v i) fun _ _ _ => by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]

section
variable [Request] [Design] [Moment]

def ray (i : I) (x : X) : X := (2 : ℝ)⁻¹ • minus x + h • perturb i

def residual (x z : X) := h⁻¹ • (z - z 0 • minus x)

def dual (x : X) : X →L[ℝ] X :=
  lin (fun z => residual x z + (2 * z 0 - countAll (residual x z)) • clk) (by
    intro v t w
    rw [show residual x (v + t • w) = residual x v + t • residual x w by
      simp only [residual, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      module]
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    module)

lemma dual_apply (x z) :
    dual x z = residual x z + (2 * z 0 - countAll (residual x z)) • clk := rfl

lemma count_dual (x z) : countAll (dual x z) = 2 * z 0 := by
  have hc : countAll clk = 1 := by
    change ∑ i, clk i = _
    simp [clk, unit, Pi.single_apply]
  rw [dual_apply, map_add, map_smul, hc, smul_eq_mul, mul_one, add_sub_cancel]

lemma perturb_dual (x z) :
    ∑ i, dual x z i • perturb i = residual x z := by
  refine Eq.trans ?_ (expand _)
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold perturb
  split
  · rename_i hi
    rw [hi, smul_zero, residual, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, minus_0,
      smul_eq_mul (z 0), mul_one, sub_self, smul_zero, zero_smul]
  · rename_i hi
    rw [dual_apply, Pi.add_apply, Pi.smul_apply, clk, unit, Pi.single_eq_of_ne hi,
      smul_zero, add_zero]

lemma ray_dual (x z) : ∑ i, dual x z i • ray i x = z := by
  simp only [ray, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, smul_comm _ h,
    ← Finset.smul_sum, perturb_dual]
  change countAll (dual x z) • _ + _ = _
  rw [count_dual, residual, smul_inv_smul₀ h_pos.ne']
  module

lemma ray_pos (i x) : 0 < ray i x 0 := by
  rw [ray, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, minus_0, perturb_0, smul_zero,
    add_zero, smul_eq_mul]
  norm_num

lemma ray_in (hx : 0 < χ x) (hs : h < 0.5) (i) : ray i x ⬝ᵥ axis x < 0 := by
  have hi : |axis x i| ≤ 1 :=
    (norm_le_pi_norm _ _).trans ((norm_le_rad _).trans_eq (rad_eq_one.mpr (axis_unit hx)))
  rw [dotProduct_comm, ray, dotProduct_add, dotProduct_smul, dotProduct_smul,
    axis_minus hx, axis_perturb, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_of_le_one_right h_pos.le (abs_le.mp hi).2, hs]

lemma smooth_ray (hx : 0 < χ x) (i) : ContDiffAt ℝ ∞ (ray i) x :=
  ((contDiffAt_const (c := (2:ℝ)⁻¹)).smul (contDiffAt_const.sub
    (smooth_axis hx))).add contDiffAt_const

lemma smooth_dual (hx : 0 < χ x) : ContDiffAt ℝ ∞ dual x := by
  apply smooth_op
  intro z
  simp only [dual_apply]
  have hr : ContDiffAt ℝ ∞ (fun y => residual y z) x :=
    (contDiffAt_const (c := h⁻¹)).smul (contDiffAt_const.sub
      ((contDiffAt_const (c := z 0)).smul (contDiffAt_const.sub (smooth_axis hx))))
  exact hr.add ((contDiffAt_const.sub
    (countAll.contDiff.comp_contDiffAt x hr)).smul contDiffAt_const)

lemma ray_front (hx : 0 < χ x) (i k) :
    Δ k x * (ray i x ⬝ᵥ dU k x) = 1 + h * (perturb i ⬝ᵥ minus x) := by
  rw [dU, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ (Δ_pos ..).ne',
    ray, add_dotProduct, smul_dotProduct, minus_norm hx,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

lemma ray_tail (hx : 0 < χ x) (i) :
    ray i x ⬝ᵥ dv x = r1⁻¹ * (h * (perturb i ⬝ᵥ plusVec x)) := by
  rw [dv, dotProduct_smul, ray, add_dotProduct, smul_dotProduct, minus_plus hx, smul_zero,
    zero_add, smul_dotProduct, smul_eq_mul, smul_eq_mul]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
