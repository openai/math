module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Coords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Placing the disk and fold cuts

Cf. Ak4 (also Ak2). Write `τ`, `t` for chamber times,
`r = τ+t`, `Y = log (8 |y|)`; physical coordinates `q, y`.
On the overlap,

`t = Y + .99 r`,  `Y = .01 t − .99 τ`.

We make the following choice of turns. The disk through the inner
chamber follows `τ = 0` to `r ≈ 6.3`. As in Ak4, turns are made
in the spacelike overlap, with a constant-`r` stretch. We take a
route to the plus rather than the minus seam: continue out at
`r ≈ 6.3` until the plus-seam plateau time `T`, turn onto the level
`t = T`, merge with the plateau and stay on the plus seam. There is
no need to turn also to a negative `r` level. The graph formula works
over the physical `y` coordinate throughout. The numbers here reflect
our launch disk and overlap radii.

The same leg will be used to continue the fold. The past chamber
layer will go from disk to minus seam; the future layer from fold
to plus seam. In E between them we want control of both
`t` and `r`: from nonnegative on the fold (until merger),
both increase as we move vertically toward the seam. See
`before_seam`, `slab_top`. Likewise `r` stays low enough
before the disk: `past_side`.

Both cuts are given as entire time graphs, oriented and spacelike
at the parts to be used. We only need these properties within
the vessel; out beyond it the data have a different continuation.
The markings of these graphs may differ from their coordinates `y`.
We choose a radial relabeling, in particular matching the fold
marking through the rounded corner and the E top, and bringing
the exterior, smooth launch data to all radii beyond the launch
region margin.

This file also develops general properties of spacelikeness for
graphs, and vertical (`q`) behavior in the cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.Make

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

open Real World Cyl Door

/-! ## Vertical behavior and clocks

We work on `domI`, the cylinder minus its positive axis.
`r` is the clipped radial clock.
-/

def x (p : V 4) := sp (toE p)
def τ (p : V 4) := toI p 0
def t (p : V 4) := toE p 0
def r (p : V 4) := radClock (x p)
/-- True log-radius of the physical spatial coordinate. -/
def Y (y : V 3) := rI y / 100

variable {p p' : V 4} {y : V 3}

lemma cd_x (hp : p ∈ domI) : ContDiffAt ℝ ∞ x p :=
  (contDiffAt_toE hp).sp

lemma cd_τ (hp : p ∈ domI) : ContDiffAt ℝ ∞ τ p :=
  (contDiff_apply _ _ 0).contDiffAt.comp _ (contDiffAt_toI hp)

lemma cd_t (hp : p ∈ domI) : ContDiffAt ℝ ∞ t p :=
  (contDiff_apply _ _ 0).contDiffAt.comp _ (contDiffAt_toE hp)

lemma cd_r (hp : p ∈ domI) : ContDiffAt ℝ ∞ r p :=
  contDiff_radClock.contDiffAt.comp _ (cd_x hp)

lemma cd_Y (hy : y ≠ 0) : ContDiffAt ℝ ∞ Y y := (contDiffAt_rI hy).div_const _

lemma x_eq (p : V 4) : x p = sp (toI p) := sp_switch _

lemma t_eq (p : V 4) : t p = r p - τ p := by
  rw [r, x_eq, t, toE, switch_time, τ]

lemma repI (hp : p ∈ domI) :
    ofI (tx (τ p) (x p)) = p := by
  rw [τ, x_eq, tx_sp, ofI_toI hp]

lemma space (hp : p ∈ domI) : x p = exp (τ p) • sp p := by
  nth_rw 3 [← repI hp]
  rw [sp_ofI, sp_tx, tx_zero, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

lemma space_ne (hp : p ∈ domI) : x p ≠ 0 ↔ sp p ≠ 0 := by
  rw [space hp]
  simp

lemma rad_eq_Y (hy : y ≠ 0) : rad y = rim * exp (Y y) :=
  (radiusAt_rI hy).symm

lemma rI_x (hne : sp p ≠ 0) : rI (x p) = 100 * τ p + rI (sp p) := by
  rw [space (.inl hne), rI_exp_smul hne]

lemma high_ne (hp : p ∈ domI) (hr : -75 ≤ r p) : sp p ≠ 0 :=
  (space_ne hp).mp (rad_pos_iff.mp (lt_of_lt_of_le (by rarith) (large_of_radClock hr)))

lemma overlap (hp : p ∈ domI) (hr : -75 ≤ r p) :
    t p = Y (sp p) + (99 / 100) * r p := by
  rw [Y, t_eq, r, radClock_eq (large_of_radClock hr), rI_x (high_ne hp hr)]
  rarith

lemma q_eq (hp : p ∈ domI) :
    p 0 = blend (r p) * exp (t p) - (1 - blend (r p)) * exp (-τ p) := by
  nth_rw 1 [← repI hp]
  rw [ofI, tx_zero, sp_tx, Pi.smul_apply, tx_zero, smul_eq_mul, qI, t_eq,
    sub_eq_add_neg (r p), exp_add, r]
  rarith

lemma q_le (hp : p ∈ domI) : p 0 ≤ exp (t p) := by
  rw [q_eq hp]
  rarith [blend_le_one (r p) * exp_pos (t p), blend_le_one (r p) * exp_pos (-τ p)]

lemma q_ge (hp : p ∈ domI) : -exp (-τ p) ≤ p 0 := by
  rw [q_eq hp]
  rarith [blend_nonneg (r p) * exp_pos (t p), blend_nonneg (r p) * exp_pos (-τ p)]

lemma q_high (hp : p ∈ domI) (hr : 1 / 2 ≤ r p) : p 0 = exp (t p) := by
  rw [q_eq hp, blend_right hr]
  rarith

lemma r_of_nonneg (hp : p ∈ domI) (hq : 0 ≤ p 0) : -75 ≤ r p := by
  by_contra! hr
  rw [q_eq hp, blend_left (by rarith [hr])] at hq
  rarith [hq, exp_pos (-τ p)]

lemma infer_high (hp : p ∈ domI) {s : ℝ} (hq : p 0 = exp s)
    (hs : Y (sp p) + 1 / 2 ≤ s) : t p = s ∧ -75 ≤ r p := by
  have hr := r_of_nonneg hp (hq ▸ (exp_pos _).le)
  have h : s ≤ t p := exp_le_exp.mp (hq ▸ q_le hp)
  rw [q_high hp (by rarith [overlap hp hr, hs, h])] at hq
  exact ⟨exp_eq_exp.mp hq, hr⟩

private lemma q_true (hne : sp p ≠ 0) :
    p 0 = blend (rI (x p)) * exp (rI (x p) - τ p) - (1 - blend (rI (x p))) * exp (-τ p) := by
  have hp : p ∈ domI := .inl hne
  nth_rw 1 [← repI hp]
  rw [ofI_tx _ ((space_ne hp).mpr hne), Pi.smul_apply, tx_zero, smul_eq_mul, qI,
    sub_eq_add_neg (rI (x p)), exp_add]
  rarith

private lemma q_axis (hp : p ∈ domI) (he : sp p = 0) : p 0 = -exp (-τ p) := by
  nth_rw 1 [← repI hp]
  rw [space hp, he, smul_zero, ofI_axis, tx_zero]

private lemma weights_strict {b b' s s' u u' : ℝ} (hb : b ≤ b') (h0 : 0 ≤ b) (h1 : b ≤ 1)
    (hs : s < s') (hu : u' < u) (hsu : 0 ≤ s' + u') :
    b * s - (1 - b) * u < b' * s' - (1 - b') * u' := by
  rcases h0.eq_or_lt with e | e
  · rarith [e * (s + u - (s' + u')), hu, hb * hsu]
  · rarith [e * hs, h1 * hu, hb * hsu]

lemma τ_mono (hp : p ∈ domI) (hp' : p' ∈ domI) (he : sp p = sp p') (hq : p 0 ≤ p' 0) :
    τ p ≤ τ p' := by
  by_cases hz : sp p = 0
  · rwa [q_axis hp hz, q_axis hp' (he ▸ hz), neg_le_neg_iff,
      exp_le_exp, neg_le_neg_iff] at hq
  have hz' : sp p' ≠ 0 := he ▸ hz
  rw [q_true hz, q_true hz', rI_x hz, rI_x hz', he] at hq
  by_contra! h
  exact hq.not_gt (weights_strict (monotone_blend (by rarith [h])) (blend_nonneg _)
    (blend_le_one _) (exp_lt_exp.mpr (by rarith [h]))
    (exp_lt_exp.mpr (neg_lt_neg h)) (by positivity))

lemma rad_mono (hp : p ∈ domI) (hp' : p' ∈ domI) (he : sp p = sp p') (hq : p 0 ≤ p' 0) :
    rad (x p) ≤ rad (x p') := by
  rw [space hp, space hp', rad_smul, rad_smul, abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _), he]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (τ_mono hp hp' he hq)) (rad_nonneg _)

lemma r_mono (hp : p ∈ domI) (hp' : p' ∈ domI) (he : sp p = sp p') (hq : p 0 ≤ p' 0)
    (hr : -75 ≤ r p) : r p ≤ r p' :=
  (le_radClock_iff hr).mpr
    (((le_radClock_iff hr).mp le_rfl).trans (rad_mono hp hp' he hq))

lemma t_mono (hp : p ∈ domI) (hp' : p' ∈ domI) (he : sp p = sp p') (hq : p 0 ≤ p' 0)
    (hr : -75 ≤ r p) : t p ≤ t p' := by
  have hr' := r_mono hp hp' he hq hr
  rw [overlap hp hr, overlap hp' (hr.trans hr'), he]
  rarith [hr']

/-! ## Spacelikeness of graphs -/

/-- Test functions for spacelikeness are rising on future vectors,
and also have nonnegative vertical derivative. For the latter
test we can use the vertical comparisons above. -/
structure Up (C : Cone 4) (p : V 4) (f : V 4 → ℝ) : Prop where
  diff : DifferentiableAt ℝ f p
  rising : Rising C p f
  vertical : 0 ≤ fderiv ℝ f p (tx 1 0)

private lemma vertical_test {f : V 4 → ℝ} (hp : p ∈ domI) (hf : DifferentiableAt ℝ f p)
    (mono : ∀ p' ∈ domI, sp p = sp p' → p 0 ≤ p' 0 → f p ≤ f p') :
    0 ≤ fderiv ℝ f p (tx 1 0) := by
  have dv := (hasDerivAt_id' (p 0)).tx (hasDerivAt_const _ (sp p))
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq _ dv (tx_sp p).symm
  apply ge_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin, dv.continuousAt.continuousWithinAt.eventually
    (isOpen_domI.mem_nhds (show tx (p 0) (sp p) ∈ domI by rwa [tx_sp]))] with q hq hq'
  change p 0 < q at hq
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, tx_sp]
  exact div_nonneg (sub_nonneg.mpr (mono _ hq' (sp_tx ..).symm hq.le)) (sub_nonneg.mpr hq.le)

abbrev cone (g : Fabric) (p : V 4) := Cone.ofSlice (met g p)

lemma up_τ {g : Fabric} (hg : Base g) (hp : p ∈ domI) (hr : rad (x p) ≤ 0.14) :
    Up (cone g p) p τ :=
  have d := (cd_τ hp).differentiableAt (by simp)
  ⟨d, hg.tau_x hp (by rwa [← x_eq]), vertical_test hp d (fun _ hp' => τ_mono hp hp')⟩

lemma up_t {g : Fabric} (hg : Base g) (hp : p ∈ domI) (hr : 0 ≤ r p) :
    Up (cone g p) p t :=
  have d := (cd_t hp).differentiableAt (by simp)
  have hr' : -75 ≤ r p := by rarith [hr]
  ⟨d, hg.t_x hp (le_trans (by norm_num [rim]) (radClock_nonneg.mp hr)),
    vertical_test hp d (fun _ hp' he hq => t_mono hp hp' he hq hr')⟩

/-- Physical graph. -/
def point (cut : V 3 → ℝ) (y : V 3) := tx (cut y) y

lemma point_time (cut : V 3 → ℝ) (y) : point cut y 0 = cut y := rfl
lemma sp_point (cut : V 3 → ℝ) (y) : sp (point cut y) = y := sp_tx ..

def offset (cut : V 3 → ℝ) (p : V 4) := p 0 - cut (sp p)

/-- The graph is spacelike with positive orientation. -/
def Across (g : Fabric) (cut : V 3 → ℝ) (y : V 3) :=
  Rising (cone g (point cut y)) (point cut y) (offset cut)

/-- Temporal test vanishing along the graph. Indeed subtracting
`offset` returns us onto the graph; differentiating shows
`df = vertical(df) * d(offset)`. -/
lemma Up.across {g : Fabric} {cut : V 3 → ℝ} {f : V 4 → ℝ}
    (h : Up (cone g (point cut y)) (point cut y) f) (dc : DifferentiableAt ℝ cut y)
    (zero : ∀ᶠ w in 𝓝 y, f (point cut w) = 0) :
    Across g cut y := by
  let e : V 4 := tx 1 0
  let j := fun p => id p - offset cut p • e
  have dc' : DifferentiableAt ℝ cut (sp (point cut y)) := by rwa [sp_point]
  have dj' : DifferentiableAt ℝ (offset cut) (point cut y) :=
    (differentiable_apply _ _).sub (dc'.comp _ differentiableAt_id.sp)
  have dj : DifferentiableAt ℝ j (point cut y) :=
    differentiableAt_id.sub (dj'.smul_const e)
  have je (p) : j p = point cut (sp p) := by
    rw [show j p = p - offset cut p • tx 1 0 from rfl,
      sub_eq_iff_eq_add, point, ← tx_smul, ← tx_add, offset, mul_one, smul_zero, add_zero,
      add_sub_cancel, tx_sp]
  have je' : j (point cut y) = point cut y := by rw [je, sp_point]
  have ev : f ∘ j =ᶠ[𝓝 (point cut y)] fun _ => 0 := by
    simp_rw [EventuallyEq, Function.comp_apply, je]
    exact (show Tendsto sp (𝓝 (point cut y)) (𝓝 y) from
      (sp_point cut y) ▸ continuous_sp.continuousAt).eventually zero
  intro v hv hn
  have hd : fderiv ℝ (f ∘ j) (point cut y) v = 0 := by
    rw [ev.fderiv_eq, fderiv_const_apply]
    rfl
  rw [fderiv_comp _ (je'.symm ▸ h.diff) dj, je', ContinuousLinearMap.comp_apply] at hd
  unfold j at hd
  rw [fderiv_fun_sub differentiableAt_id (dj'.smul_const e),
    fderiv_smul_const dj', sub_apply,
    ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul,
    fderiv_id, ContinuousLinearMap.id_apply] at hd
  exact pos_of_mul_pos_left (by rarith [h.rising v hv hn, hd]) h.vertical

lemma Across.congr {g : Fabric} {cut new : V 3 → ℝ} (h : Across g cut y)
    (he : new =ᶠ[𝓝 y] cut) : Across g new y := by
  have hp : point new y = point cut y := congrArg (tx · y) he.self_of_nhds
  rw [Across, hp]
  have ev : offset new =ᶠ[𝓝 (point cut y)] offset cut := by
    have hes : Tendsto sp (𝓝 (point cut y)) (𝓝 y) :=
      (sp_point cut y) ▸ continuous_sp.continuousAt
    filter_upwards [hes.eventually he] with p hp'
    rw [offset, offset, hp']
  exact (rising_congr ev).mpr h

variable {C : Cone 4} {f g : V 4 → ℝ}

lemma Up.add (hf : Up C p f) (hg : Up C p g) : Up C p (f + g) := by
  refine ⟨hf.diff.add hg.diff, hf.rising.add hg.rising hf.diff hg.diff, ?_⟩
  rw [fderiv_add hf.diff hg.diff]
  exact add_nonneg hf.vertical hg.vertical

lemma Up.cast_line (hf : Up C p f) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a (f p)) (ha : 0 < a) : Up C p (φ ∘ f) := by
  refine ⟨hφ.differentiableAt.comp _ hf.diff, (rising_comp hf.diff hφ ha).mpr hf.rising, ?_⟩
  rw [(hφ.hasFDerivAt.comp _ hf.diff.hasFDerivAt).fderiv]
  exact mul_nonneg hf.vertical ha.le

lemma Up.mul (hf : Up C p f) {a : ℝ} (ha : 0 < a) : Up C p (fun q => a * f q) :=
  hf.cast_line ((hasDerivAt_id' _).const_mul a) (by rwa [mul_one])

lemma Up.sub (hf : Up C p f) (b : ℝ) : Up C p (fun q => f q - b) :=
  hf.cast_line ((hasDerivAt_id' _).sub_const b) zero_lt_one

private lemma Up.turn (hf : Up C p f) (hg : Up C p g) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a ((f - g) p)) (ha : a ∈ Icc 0 1) :
    Up C p (f - φ ∘ (f - g)) := by
  have h := hf.diff.hasFDerivAt.sub
    (hφ.hasFDerivAt.comp _ (hf.diff.hasFDerivAt.sub hg.diff.hasFDerivAt))
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · rw [Rising, h.fderiv]
    intro v hv hn
    change 0 < fderiv ℝ f p v - (fderiv ℝ f p v - fderiv ℝ g p v) * a
    rcases ha.1.eq_or_lt with e | e
    · rw [← e, mul_zero, sub_zero]
      exact hf.rising v hv hn
    · rarith [ha.2 * hf.rising v hv hn, e * hg.rising v hv hn]
  · rw [h.fderiv]
    change 0 ≤ fderiv ℝ f p (tx 1 0) - (fderiv ℝ f p (tx 1 0) - fderiv ℝ g p (tx 1 0)) * a
    rarith [ha.2 * hf.vertical, ha.1 * hg.vertical]

open World.Panel (bend deriv_bend contDiff_bend bend_lo bend_hi bend_nonneg le_bend bend_small)

def below (a b : ℝ) := a - bend (a - b)
def above (a b : ℝ) := a - (-bend (-(a - b)))

lemma Up.below (hf : Up C p f) (hg : Up C p g) :
    Up C p (fun q => below (f q) (g q)) :=
  hf.turn hg ((contDiff_bend.differentiable (by simp) _).hasDerivAt) (deriv_bend _)

lemma Up.above (hf : Up C p f) (hg : Up C p g) :
    Up C p (fun q => above (f q) (g q)) :=
  have hneg := (hasDerivAt_id' ((f - g) p)).neg
  have h := ((contDiff_bend.differentiable (by simp) _).hasDerivAt.comp _ hneg).neg
  hf.turn hg h (by simpa using deriv_bend _)

lemma sub_below (a b c : ℝ) : a - below b c = above (a - b) (a - c) := by
  rw [below, above, show -(a - b - (a - c)) = b - c by rarith]
  rarith

lemma below_eq_left {a b : ℝ} (h : a ≤ b - 1 / 20) : below a b = a := by
  rw [below, bend_lo (by rarith [h]), sub_zero]

lemma below_eq_right {a b : ℝ} (h : b ≤ a - 1 / 20) : below a b = b := by
  rw [below, bend_hi (by rarith [h]), sub_sub_cancel]

lemma below_le_left (a b : ℝ) : below a b ≤ a := sub_le_self _ (bend_nonneg _)

lemma below_le_right (a b : ℝ) : below a b ≤ b :=
  sub_le_comm.mpr (le_bend _)

lemma le_below {a b c : ℝ} (ha : c ≤ a - 1 / 20) (hb : c ≤ b) : c ≤ below a b := by
  rcases le_total (a - b) (-(1 / 20)) with h | h
  · rw [below_eq_left (by rarith [h])]
    rarith [ha]
  rcases le_total (1 / 20) (a - b) with h' | h'
  · rwa [below_eq_right (by rarith [h'])]
  exact ha.trans (sub_le_sub_left (bend_small h h').1 _)

/-! ## Door size inequalities -/

structure High (P : Pattern) : Prop extends P.Good where
  time : 100 < P.T

variable {P : Pattern}

lemma High.big (h : High P) : 100 < P.Q := by
  rw [← h.exp_T]
  rarith [h.time, add_one_le_exp P.T]

lemma High.bound (h : High P) : P.ℓ - P.u ≤ -10 := by
  have h₁ := h.big
  rw [Pattern.Q] at h₁
  linarith only [h₁, (abs_lt.mp h.small).2]

lemma High.inner (h : High P) (hy : radClock y ≤ 100 * P.T) : rad y < P.B := by
  refine lt_of_le_of_lt ((radClock_le_iff (by rarith [h.time])).mp hy) ?_
  rw [radiusAt, rim, show 100 * P.T / 100 = P.T by rarith, h.exp_T]
  rarith [h.Q_lt_B, h.big]

lemma High.lower (h : High P) (hy : radClock y ≤ 100 * P.T) : P.minus y ≤ -10 :=
  (h.minus_inner (h.inner hy).le).le.trans h.bound

lemma High.upper (h : High P) (hy : radClock y ≤ 100 * P.T) : P.plus y = P.Q :=
  h.plus_inner (h.inner hy).le

lemma clock_ne (hy : -75 ≤ radClock y) : y ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by rarith) (large_of_radClock hy))

lemma Y_eq (hy : -75 ≤ radClock y) : Y y = radClock y / 100 := by
  rw [Y, radClock_eq (large_of_radClock hy)]

/-! ## Disk and leg -/

local notation "leg" => (63 / 10 : ℝ)

/-- E time for the route turning from disk onto leg and seam.
As functions of `Y`, this is the rounded min of the lines
where `τ = 0`, `r = 6.3`, `t = T` respectively. -/
def route (P : Pattern) (Y : ℝ) :=
  below (100 * Y) (below (Y + (99 / 100) * leg) P.T)

def hub (P : Pattern) (y : V 3) := exp (route P (radClock y / 100))

def disk (P : Pattern) (y : V 3) : ℝ :=
  if radClock y ≤ 6 then ofI (tx 0 y) 0
  else if radClock y ≤ 100 * (P.T - 2) then hub P y
  else P.plus y

lemma cd_below {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun s => below (f s) (g s)) :=
  hf.sub (contDiff_bend.comp (hf.sub hg))

lemma cd_route (P : Pattern) : ContDiff ℝ ∞ (route P) :=
  cd_below (contDiff_const.mul contDiff_id)
    (cd_below (contDiff_id.add contDiff_const) contDiff_const)

lemma cd_hub (P : Pattern) : ContDiff ℝ ∞ (hub P) :=
  ((cd_route P).comp (contDiff_radClock.div_const _)).exp

lemma route_le (P : Pattern) (Y : ℝ) :
    route P Y ≤ Y + (99 / 100) * leg :=
  (below_le_right ..).trans (below_le_left ..)

lemma route_le_time (P : Pattern) (Y : ℝ) : route P Y ≤ P.T :=
  (below_le_right ..).trans (below_le_right ..)

lemma route_ge (P : Pattern) {Y : ℝ} (hl : 5 ≤ 100 * Y) (hu : Y ≤ P.T - 1) :
    Y + 1 ≤ route P Y :=
  le_below (by rarith [hl]) (le_below (by rarith) (by rarith [hu]))

lemma x_ofI (u : V 4) : x (ofI u) = sp u := by rw [x_eq, toI_ofI]
lemma τ_ofI (u : V 4) : τ (ofI u) = u 0 := by rw [τ, toI_ofI]

lemma sp_disk_core (y : V 3) : sp (ofI (tx 0 y)) = y := by simp
lemma r_disk_core (y : V 3) : r (ofI (tx 0 y)) = radClock y := by
  rw [r, x_ofI, sp_tx]

lemma t_disk_core (y : V 3) : t (ofI (tx 0 y)) = radClock y := by
  rw [t_eq, r_disk_core, τ_ofI, tx_zero, sub_zero]

lemma disk_core (P : Pattern) (hy : radClock y ≤ 6) : disk P y = ofI (tx 0 y) 0 :=
  ite_eq_left hy

lemma disk_core_point (P : Pattern) (hy : radClock y ≤ 6) :
    point (disk P) y = ofI (tx 0 y) := by
  simpa only [point, disk_core P hy, sp_disk_core] using tx_sp (ofI (tx 0 y))

lemma open_core (hy : radClock y < 6) : ∀ᶠ w in 𝓝 y, radClock w ≤ 6 :=
  contDiff_radClock.continuous.continuousAt.eventually (ge_mem_nhds hy)

lemma disk_mem (P : Pattern) (y : V 3) : point (disk P) y ∈ domI := by
  rcases le_or_gt (radClock y) 6 with hl | hl
  · rw [disk_core_point P hl]
    exact ofI_mem _
  · left
    rw [sp_point]
    exact clock_ne (by rarith [hl])

namespace High

variable (h : High P)
include h

lemma disk_tail (hy : 100 * (P.T - 2) < radClock y) : disk P y = P.plus y := by
  rw [disk, ite_eq_right (by rarith [hy, h.time]), ite_eq_right hy.not_ge]

lemma tail_near (hy : 100 * (P.T - 2) < radClock y) :
    disk P =ᶠ[𝓝 y] P.plus :=
  (contDiff_radClock.continuous.continuousAt.eventually (lt_mem_nhds hy)).mono fun _ => h.disk_tail

lemma disk_hub (hy : radClock y ∈ Icc 5 (100 * (P.T - 1))) : disk P y = hub P y := by
  obtain ⟨hl, hu⟩ := hy
  rw [disk]
  split
  next h₆ =>
    rw [hub, route, below_eq_left, q_high (ofI_mem _) (by rw [r_disk_core]; rarith [hl]),
      t_disk_core, show 100 * (radClock y / 100) = radClock y by rarith]
    rw [le_sub_iff_add_le]
    exact le_below (by rarith [h₆]) (by rarith [h₆, h.time])
  split
  · rfl
  next h₂ =>
    have e : 100 * (P.T - 2) < radClock y := not_le.mp h₂
    rw [hub, h.upper (by rarith [hu]), route, below_eq_right (a := _ + _),
      below_eq_right, h.exp_T]
    · rarith [e, h.time]
    · rarith [e]

lemma hub_near (hy : radClock y ∈ Icc 6 (100 * (P.T - 2))) :
    disk P =ᶠ[𝓝 y] hub P :=
  (contDiff_radClock.continuous.continuousAt.eventually
    (Icc_mem_nhds (by rarith [hy.1]) (by rarith [hy.2]))).mono fun _ => h.disk_hub

lemma cd_disk : ContDiff ℝ ∞ (disk P) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge (radClock y) 6 with hl | hl
  · exact ((contDiff_apply ℝ ℝ 0).comp (contDiff_ofI.comp
      (contDiff_const.tx contDiff_id))).contDiffAt.congr_of_eventuallyEq
      ((open_core hl).mono fun _ => disk_core P)
  rcases le_or_gt (radClock y) (100 * (P.T - 2)) with hu | hu
  · exact (cd_hub P).contDiffAt.congr_of_eventuallyEq (h.hub_near ⟨hl, hu⟩)
  · exact h.cd_plus.contDiffAt.congr_of_eventuallyEq (h.tail_near hu)

lemma disk_between (y : V 3) : disk P y ∈ Icc (P.minus y) (P.plus y) := by
  rcases lt_or_ge (100 * (P.T - 2)) (radClock y) with hu | hu
  · rw [h.disk_tail hu]
    exact ⟨h.minus_le_plus y, le_rfl⟩
  have hi : radClock y ≤ 100 * P.T := by rarith [hu]
  rw [h.upper hi, ← h.exp_T]
  suffices disk P y ∈ Icc (-1) (exp P.T) from
    ⟨by rarith [h.lower hi, this.1], this.2⟩
  rcases le_or_gt (radClock y) 6 with hl | hl
  · rw [disk_core P hl]
    constructor
    · simpa only [τ_ofI, tx_zero, neg_zero, exp_zero] using q_ge (ofI_mem (tx 0 y))
    · apply (q_le (ofI_mem _)).trans
      rw [t_disk_core, exp_le_exp]
      rarith [hl, h.time]
  · rw [(h.hub_near ⟨hl.le, hu⟩).self_of_nhds, hub]
    exact ⟨le_trans (by rarith) (exp_pos _).le, exp_le_exp.mpr (route_le_time ..)⟩

lemma disk_leg (hy : radClock y ∈ Icc 5 (100 * (P.T - 1))) :
    t (point (disk P) y) = route P (radClock y / 100) ∧
    r (point (disk P) y) ∈ Icc 0 leg ∧ 0 ≤ t (point (disk P) y) := by
  have lo := route_ge P (Y := radClock y / 100) (by rarith [hy.1]) (by rarith [hy.2])
  have wy := (congrArg Y (sp_point (disk P) y)).trans (Y_eq (by rarith [hy.1]))
  have eq := (point_time (disk P) y).trans (h.disk_hub hy)
  rw [hub] at eq
  obtain ⟨et, hr⟩ := infer_high (disk_mem ..) eq (by rarith [lo, wy])
  have e := overlap (disk_mem ..) hr
  rw [wy, et] at e
  refine ⟨et, ⟨?_, ?_⟩, ?_⟩
  · rarith [lo, e]
  · rarith [e, route_le P (radClock y / 100)]
  · rarith [et, lo, hy.1]

omit h in
lemma wider (hy : radClock y ∈ Icc 6 (100 * (P.T - 2))) :
    ∀ᶠ w in 𝓝 y, radClock w ∈ Icc 5 (100 * (P.T - 1)) :=
  contDiff_radClock.continuous.continuousAt.eventually
    (Icc_mem_nhds (by rarith [hy.1]) (by rarith [hy.2]))

lemma disk_radius (y) : r (point (disk P) y) ≤ leg := by
  rcases le_or_gt (radClock y) 6 with hl | hl
  · rw [disk_core_point P hl, r_disk_core]
    rarith [hl]
  rcases le_or_gt (radClock y) (100 * (P.T - 2)) with hu | hu
  · exact (h.disk_leg ((wider ⟨hl.le, hu⟩).self_of_nhds)).2.1.2
  by_contra! hr
  have e := (point_time (disk P) y).trans (h.disk_tail hu)
  rw [q_high (disk_mem ..) (by rarith [hr])] at e
  have le := e.le.trans (h.plus_le y)
  rw [← h.exp_T, exp_le_exp,
    overlap (disk_mem ..) (by rarith [hr]), sp_point, Y_eq (by rarith [hl])] at le
  rarith [hu, hr, le]

/-- While off the seam, on or beyond the corner ring. -/
lemma disk_slab (hl : 0 ≤ radClock y) (hoff : disk P y < P.plus y) :
    0 ≤ r (point (disk P) y) ∧ 0 ≤ t (point (disk P) y) ∧
    radClock y ≤ 100 * (P.T - 2) := by
  have hu : radClock y ≤ 100 * (P.T - 2) :=
    le_of_not_gt fun he => hoff.ne (h.disk_tail he)
  rcases le_or_gt (radClock y) 6 with hc | hc
  · rw [disk_core_point P hc, r_disk_core, t_disk_core]
    exact ⟨hl, hl, hu⟩
  have hg := h.disk_leg ((wider ⟨hc.le, hu⟩).self_of_nhds)
  exact ⟨hg.2.1.1, hg.2.2, hu⟩

lemma outer_clock (hy : 2 * P.B ≤ rad y) : 100 * P.T < radClock y :=
  lt_of_not_ge fun h' => not_lt_of_ge hy (by rarith [h.inner h', h.B_pos])

lemma disk_outer (hy : 2 * P.B ≤ rad y) :
    disk P y = P.minus y ∧ disk P y = P.plus y := by
  rw [h.disk_tail (by rarith [h.outer_clock hy]), h.plus_outer hy, h.minus_outer hy]
  exact ⟨rfl, rfl⟩

end High

/-- Leaving room before 0.135. -/
lemma leg_bound : radiusAt leg < 0.134 := by
  rw [radiusAt, rim, ← mul_lt_mul_iff_left₀ (exp_pos (-(leg / 100))), mul_assoc,
    ← exp_add, add_neg_cancel, exp_zero]
  linarith only [add_one_le_exp (-(leg / 100))]

lemma x_small (hr : r p ≤ leg) : rad (x p) < 0.134 :=
  ((radClock_le_iff (by rarith)).mp hr).trans_lt leg_bound

namespace High
variable (h : High P)
include h

/-! ## Spacelikeness of the disk -/

/-- Defining function through both turns. On the overlap it's
`t - route P Y`. -/
def legTest (P : Pattern) (p : V 4) :=
  above (99 * τ p)
    (above ((99 / 100) * (τ p + t p - leg)) (t p - P.T))

lemma legTest_zero (hy : radClock y ∈ Icc 6 (100 * (P.T - 2))) :
    ∀ᶠ w in 𝓝 y, legTest P (point (disk P) w) = 0 := by
  filter_upwards [wider hy] with w hw
  obtain ⟨et, ⟨hr, -⟩, -⟩ := h.disk_leg hw
  let p := point (disk P) w
  have e := overlap (disk_mem P w) (by rarith [hr])
  rw [sp_point, Y_eq (by rarith [hw.1])] at e
  have e₁ : t p - 100 * (radClock w / 100) = 99 * τ p := by rarith [e, t_eq p]
  have e₂ : t p - (radClock w / 100 + (99 / 100) * leg) =
      99 / 100 * (τ p + t p - leg) := by rarith [e, t_eq p]
  have z : t p - route P (radClock w / 100) = 0 := sub_eq_zero.mpr et
  rw [route, sub_below, sub_below, e₁, e₂] at z
  exact z

lemma disk_up_τ {g : Fabric} (hg : Base g) (y) :
    Up (cone g (point (disk P) y)) (point (disk P) y) τ :=
  up_τ hg (disk_mem ..) ((x_small (h.disk_radius y)).le.trans (by norm_num))

lemma across_disk {g : Fabric} (hg : Base g) (hu : P.Upright (met g)) (y) :
    Across g (disk P) y := by
  have d := h.cd_disk.differentiable (by simp) y
  have ut := h.disk_up_τ hg y
  rcases lt_or_ge (radClock y) 6 with hl | hl
  · apply ut.across d
    filter_upwards [open_core hl] with w hw
    rw [disk_core_point P hw, τ_ofI, tx_zero]
  rcases le_or_gt (radClock y) (100 * (P.T - 2)) with hi | hi
  · have ht := up_t hg (disk_mem P y)
      (h.disk_leg ((wider ⟨hl, hi⟩).self_of_nhds)).2.1.1
    apply Up.across _ d (h.legTest_zero ⟨hl, hi⟩)
    exact (ut.mul (by rarith)).above
      ((((ut.add ht).sub _).mul (by rarith)).above (ht.sub _))
  apply Across.congr _ (h.tail_near hi)
  intro v hv hn
  have uu := (hu (point P.plus y) (h.plus_ne y)
    (by rw [point_time, sp_point]; exact ⟨h.minus_le_plus y, le_rfl⟩)).1
  rw [← grad_dot]
  exact uu v hv hn

end High

/-! ## Smooth radial relabeling -/

namespace Radial

/-- Radius change. -/
structure Good (f : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  deriv_pos : ∀ a, 0 < deriv f a
  left : ∃ c > 0, ∃ d > 0, ∀ a, a ≤ d → f a = c * a
  right : ∃ d, ∀ a, d ≤ a → f a = a

def send (f : ℝ → ℝ) (z : V 3) : V 3 := (f (rad z) / rad z) • z

lemma send_scale {f : ℝ → ℝ} {c : ℝ} {z} (h : f (rad z) = c * rad z) :
    send f z = c • z := by
  by_cases hz : z = 0
  · simp [hz, send]
  rw [send, h, mul_div_cancel_right₀ _ (rad_eq_zero.not.mpr hz)]

lemma send_fixed {f : ℝ → ℝ} {z} (h : f (rad z) = rad z) : send f z = z := by
  simpa only [one_smul] using send_scale (c := 1) (h.trans (one_mul _).symm)

lemma cd_send {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∃ c, ∀ᶠ a in 𝓝 0, f a = c * a) :
    ContDiff ℝ ∞ (send f) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    obtain ⟨c, hc⟩ := h
    refine ((contDiff_const (c := c)).smul contDiff_id).contDiffAt.congr_of_eventuallyEq ?_
    have ct : Tendsto (rad (n := 3)) (𝓝 0) (𝓝 0) := by
      simpa only [rad_zero] using (continuous_rad (n := 3)).tendsto 0
    exact (ct.eventually hc).mono fun _ => send_scale
  · exact (((hf.contDiffAt.comp _ (contDiffAt_rad hz)).div (contDiffAt_rad hz)
      (rad_eq_zero.not.mpr hz)).smul contDiffAt_id)

lemma send_rad {f : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0) (z) :
    rad (send f z) = f (rad z) := by
  by_cases hz : z = 0
  · simp [hz, send, h0]
  have hr := rad_pos_iff.mpr hz
  have hp := h0 ▸ hf hr
  rw [send, rad_smul, abs_of_pos (div_pos hp hr), div_mul_cancel₀ _ hr.ne']

lemma send_inv {f g : ℝ → ℝ} (hf : StrictMono f) (h0 : f 0 = 0)
    (he : Function.LeftInverse g f) (z) :
    send g (send f z) = z := by
  by_cases hz : z = 0
  · simp [hz, send]
  have hr := rad_pos_iff.mpr hz
  have hp : 0 < f (rad z) := h0 ▸ hf hr
  rw [send, send_rad hf h0, he, send, smul_smul, div_mul_div_cancel₀ hp.ne',
    div_self hr.ne', one_smul]

namespace Good
variable {f : ℝ → ℝ} (h : Good f)
include h

lemma strict : StrictMono f := strictMono_of_deriv_pos h.deriv_pos

lemma zero : f 0 = 0 := by
  obtain ⟨_, _, _, hd, he⟩ := h.left
  rw [he _ hd.le, mul_zero]

lemma surj : Function.Surjective f := by
  obtain ⟨c, hc, d, _, he⟩ := h.left
  obtain ⟨b, hb⟩ := h.right
  intro x
  apply intermediate_value_univ (min d (x / c)) (max b x) h.cd.continuous
  rw [he _ (min_le_left ..), hb _ (le_max_left ..)]
  refine ⟨?_, le_max_right ..⟩
  rw [mul_comm, ← le_div_iff₀ hc]
  exact min_le_right ..

def iso := h.strict.orderIsoOfSurjective _ h.surj

lemma inv_zero : h.iso.symm 0 = 0 :=
  h.iso.symm_apply_eq.mpr h.zero.symm

lemma cd_push : ContDiff ℝ ∞ (send f) := by
  obtain ⟨c, _, _, hd, he⟩ := h.left
  exact cd_send h.cd ⟨c, (eventually_le_nhds hd).mono he⟩

lemma cd_inv : ContDiff ℝ ∞ (send h.iso.symm) := by
  refine cd_send (h.iso.toHomeomorph.contDiff_symm_deriv (fun a => (h.deriv_pos a).ne')
    (fun a => (h.cd.differentiable (by simp) a).hasDerivAt) h.cd) ?_
  obtain ⟨c, hc, d, hd, he⟩ := h.left
  refine ⟨c⁻¹, ?_⟩
  have he' : h.iso.symm 0 < d := h.inv_zero.symm ▸ hd
  filter_upwards [h.iso.symm.continuous.continuousAt.eventually
    (eventually_le_nhds he')] with a ha
  rw [eq_inv_mul_iff_mul_eq₀ hc.ne', ← he _ ha]
  exact h.iso.apply_symm_apply a

def diffeo : V 3 ≃ₜ V 3 where
  toFun := send f
  invFun := send h.iso.symm
  left_inv := send_inv h.strict h.zero (fun a => h.iso.symm_apply_apply a)
  right_inv := send_inv h.iso.symm.strictMono h.inv_zero (fun a => h.iso.apply_symm_apply a)
  continuous_toFun := h.cd_push.continuous
  continuous_invFun := h.cd_inv.continuous

lemma rad_diffeo (z) : rad (h.diffeo z) = f (rad z) := send_rad h.strict h.zero _

lemma fixed {z} (hz : f (rad z) = rad z) : h.diffeo z = z := send_fixed hz

end Good
end Radial

/-! ## Outer label

For both cuts, change the labeling on the leg, so that the labels
of radius ≥ 1/4 are well out in the static region of smooth data.
-/

def extension (a : ℝ) := smoothTransition (20 * a - 4)

lemma extension_cd : ContDiff ℝ ∞ extension :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma extension_mono : Monotone extension :=
  fun _ _ h => smoothTransition.monotone (by rarith [h])

def stretch (R a : ℝ) :=
  a + 2 / 3 * (extension a * bend (9 / 10 * R - a))

lemma stretch_in (R : ℝ) {a} (ha : a ≤ 1 / 5) : stretch R a = a := by
  rw [stretch, extension, smoothTransition.zero_of_nonpos (by rarith [ha]),
    zero_mul, mul_zero, add_zero]

lemma stretch_far (R : ℝ) {a} (ha : 9 / 10 * R + 1 / 20 ≤ a) : stretch R a = a := by
  rw [stretch, bend_lo (by rarith [ha]), mul_zero, mul_zero, add_zero]

lemma stretch_big {R a : ℝ} (hR : 1 ≤ R) (ha : 1 / 4 ≤ a) :
    R / 2 < stretch R a := by
  rw [stretch, extension, smoothTransition.one_of_one_le (by rarith [ha])]
  rarith [le_bend (9 / 10 * R - a), hR, ha]

lemma stretch_ge (R a : ℝ) : a ≤ stretch R a :=
  le_add_of_nonneg_right (mul_nonneg (by rarith)
    (mul_nonneg (smoothTransition.nonneg _) (bend_nonneg _)))

lemma stretch_good (R : ℝ) : Radial.Good (stretch R) where
  cd := contDiff_id.add (contDiff_const.mul (extension_cd.mul
    (contDiff_bend.comp (contDiff_const.sub contDiff_id))))
  left := ⟨1, one_pos, 1 / 5, by rarith, fun _ ha =>
    (stretch_in R ha).trans (one_mul _).symm⟩
  right := ⟨_, fun _ => stretch_far R⟩
  deriv_pos a := by
    have di := hasDerivAt_id' a
    have db := (contDiff_bend.differentiable (by simp) _).hasDerivAt.comp _
      (di.const_sub (9 / 10 * R))
    have de := (extension_cd.differentiable (by simp) a).hasDerivAt
    have hd : HasDerivAt (stretch R) _ a := di.add ((de.mul db).const_mul _)
    have hb := (deriv_bend (9 / 10 * R - a)).2
    have he : 0 ≤ extension a := smoothTransition.nonneg _
    have he' : extension a ≤ 1 := smoothTransition.le_one _
    rw [hd.deriv, Function.comp_apply]
    rarith [extension_mono.deriv_nonneg (x := a) * bend_nonneg (9 / 10 * R - a),
      hb * he, he']

def outer (R : ℝ) : V 3 ≃ₜ V 3 := (stretch_good R).diffeo

lemma rad_outer (R z) : rad (outer R z) = stretch R (rad z) :=
  (stretch_good R).rad_diffeo _

lemma outer_fixed (R) {z} (hz : rad z ≤ 1 / 5) : outer R z = z :=
  (stretch_good R).fixed (stretch_in R hz)

lemma outer_far (R) {z} (hz : 9 / 10 * R + 1 / 20 ≤ rad z) : outer R z = z :=
  (stretch_good R).fixed (stretch_far R hz)

/-! ## Inner label

For the fold we also use the panel marking where necessary.
The physical spatial point of `ofI (Panel.mark z)` is
`exp (-.98 * τ) • z`. We only need the panel marking for
label clocks down to -75. We extend the *spatial map* as
a smooth radial diffeomorphism right to the center (clipping
the clock monotonically).
-/

def inset (a : ℝ) := 1 / 8 + bend (8 * a - 1 / 8)
def innerTime (a : ℝ) := bend (-(100 * log (inset a)))
def innerScale (a : ℝ) := exp (-(98 / 100) * innerTime a)
def shrink (a : ℝ) := innerScale a * a

lemma inset_pos (a : ℝ) : 0 < inset a :=
  add_pos_of_pos_of_nonneg (by rarith) (bend_nonneg _)

lemma inset_big {a} (ha : 1 / 32 ≤ a) : inset a = 8 * a := by
  rw [inset, bend_hi (by rarith [ha]), add_sub_cancel]

lemma innerTime_nonneg (a : ℝ) : 0 ≤ innerTime a := bend_nonneg _
lemma scale_pos (a : ℝ) : 0 < innerScale a := exp_pos _

lemma scale_le (a : ℝ) : innerScale a ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by rarith) (innerTime_nonneg _))

lemma scale_cd : ContDiff ℝ ∞ innerScale := by
  have hi : ContDiff ℝ ∞ inset :=
    contDiff_const.add (contDiff_bend.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have ht : ContDiff ℝ ∞ innerTime :=
    contDiff_bend.comp (contDiff_const.mul (hi.log fun a => (inset_pos a).ne')).neg
  exact (contDiff_const.mul ht).exp

lemma scale_mono : Monotone innerScale := by
  have hb : Monotone bend := monotone_of_deriv_nonneg
    (contDiff_bend.differentiable (by simp)) (fun a => (deriv_bend a).1)
  intro a b hab
  have hi : inset a ≤ inset b := add_le_add_right (hb (by rarith [hab])) _
  have ht : innerTime b ≤ innerTime a := hb (by rarith [log_le_log (inset_pos _) hi])
  exact exp_le_exp.mpr (by rarith [ht])

lemma scale_small {a} (ha : a ≤ 1 / 200) : innerScale a = innerScale 0 := by
  unfold innerScale innerTime inset
  rw [bend_lo (x := 8 * a - _) (by rarith [ha]), bend_lo (x := 8 * 0 - _) (by rarith)]

lemma shrink_left {a} (ha : a ≤ 1 / 200) : shrink a = innerScale 0 * a := by
  rw [shrink, scale_small ha]

lemma shrink_large {a} (ha : radiusAt (1 / 20) ≤ a) : shrink a = a := by
  have hl : 1 / 32 ≤ a := (radiusAt_large (by rarith)).trans ha
  have he : (1 / 20) / 100 ≤ log (8 * a) :=
    (le_log_iff_exp_le (by rarith [hl])).mpr (by unfold radiusAt rim at ha; rarith [ha])
  rw [shrink, innerScale, innerTime, inset_big hl, bend_lo (by rarith [he]), mul_zero,
    exp_zero, one_mul]

lemma shrink_good : Radial.Good shrink where
  cd := scale_cd.mul contDiff_id
  left := ⟨_, scale_pos _, _, by rarith, fun _ => shrink_left⟩
  right := ⟨_, fun _ => shrink_large⟩
  deriv_pos a := by
    rcases le_or_gt 0 a with ha | ha
    · have hd : HasDerivAt shrink _ a :=
        (scale_cd.differentiable (by simp) a).hasDerivAt.mul (hasDerivAt_id' a)
      rw [hd.deriv, mul_one]
      exact add_pos_of_nonneg_of_pos (mul_nonneg scale_mono.deriv_nonneg ha) (scale_pos _)
    · have hd : HasDerivAt shrink _ a :=
        ((hasDerivAt_id' a).const_mul (innerScale 0)).congr_of_eventuallyEq
          ((eventually_le_nhds (by rarith [ha])).mono fun _ => shrink_left)
      rw [hd.deriv, mul_one]
      exact scale_pos _

def innerMap : V 3 ≃ₜ V 3 := shrink_good.diffeo

lemma rad_inner (z) : rad (innerMap z) = shrink (rad z) :=
  shrink_good.rad_diffeo _

lemma inner_large {z} (hz : 1 / 20 ≤ radClock z) : innerMap z = z :=
  shrink_good.fixed (shrink_large ((le_radClock_iff (by rarith)).mp hz))

lemma innerTime_eq {z} (hz : -75 ≤ radClock z) :
    innerTime (rad z) = bend (-radClock z) := by
  rw [innerTime, inset_big (large_of_radClock hz), radClock_eq_log (large_of_radClock hz)]

lemma inner_le (z) : rad (innerMap z) ≤ rad z := by
  rw [rad_inner]
  exact mul_le_of_le_one_left (rad_nonneg _) (scale_le _)

/-! ## Fold label and point -/

def label (R : ℝ) : V 3 ≃ₜ V 3 := innerMap.trans (outer R)

lemma cd_outer (R : ℝ) : ContDiff ℝ ∞ (outer R) :=
  (stretch_good R).cd_push

lemma cd_outer_inv (R : ℝ) : ContDiff ℝ ∞ (outer R).symm :=
  (stretch_good R).cd_inv

lemma cd_label (R : ℝ) : ContDiff ℝ ∞ (label R) :=
  (cd_outer R).comp shrink_good.cd_push

lemma cd_label_inv (R : ℝ) : ContDiff ℝ ∞ (label R).symm :=
  shrink_good.cd_inv.comp (cd_outer_inv R)

lemma outer_zero (R) : outer R 0 = 0 := outer_fixed R (by rw [rad_zero]; rarith)

lemma label_zero (R) : label R 0 = 0 := by
  have he : innerMap 0 = 0 := shrink_good.fixed (by rw [rad_zero, shrink_good.zero])
  rw [label, Homeomorph.trans_apply, he, outer_zero]

variable {R : ℝ} {z : V 3}

lemma leg_fifth : radiusAt leg ≤ 1 / 5 := leg_bound.le.trans (by norm_num)

lemma small_fifth (hz : radClock z ≤ leg) : rad z ≤ 1 / 5 :=
  ((radClock_le_iff (by rarith)).mp hz).trans leg_fifth

lemma label_core (R) (hz : radClock z ≤ leg) : label R z = innerMap z :=
  outer_fixed R ((inner_le _).trans (small_fifth hz))

lemma label_clock_low (R) {a} (ha : a ∈ Icc (-75) leg) (hz : radClock z ≤ a) :
    radClock (label R z) ≤ a := by
  rw [label_core R (hz.trans ha.2), radClock_le_iff ha.1]
  exact (inner_le _).trans ((radClock_le_iff ha.1).mp hz)

lemma label_leg (R) (hz : 1 / 20 ≤ radClock z) : label R z = outer R z := by
  rw [label, Homeomorph.trans_apply, inner_large hz]

lemma label_clock_high (R) (hz : 1 / 20 ≤ radClock z) :
    radClock z ≤ radClock (label R z) := by
  have hl : -75 ≤ radClock z := by rarith [hz]
  rw [le_radClock_iff hl, label_leg R hz, rad_outer]
  exact ((le_radClock_iff hl).mp le_rfl).trans (stretch_ge _ _)

lemma label_ne (R) (hz : z ≠ 0) : label R z ≠ 0 :=
  (label_zero R) ▸ (label R).injective.ne hz

open World.Panel (mark)

lemma sp_mark (R) (hz : radClock z ∈ Icc (-75) leg) :
    sp (ofI (mark z)) = label R z := by
  have hi : innerMap z = innerScale (rad z) • z := Radial.send_scale rfl
  rw [label_core R hz.2, hi, innerScale, innerTime_eq hz.1, sp_ofI]
  unfold mark Panel.shift
  dsimp only
  rw [tx_zero, sp_tx, smul_smul, ← exp_add]
  congr 2
  rarith

lemma label_tiny (R) (hz : radClock z ≤ -75) :
    rad (label R z) ≤ rim * exp (-73) := by
  have he : innerTime (radiusAt (-75)) = 75 := by
    rw [innerTime, inset_big (radiusAt_large le_rfl), radiusAt, rim,
      ← mul_assoc, show (8 : ℝ) * (1 / 8) = 1 by rarith, one_mul, log_exp, bend_hi (by rarith)]
    rarith
  rw [label_core R (by rarith [hz]), rad_inner]
  apply (shrink_good.strict.monotone ((radClock_le_iff le_rfl).mp hz)).trans
  rw [shrink, innerScale, he, radiusAt, mul_left_comm, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by rarith)) rim_pos.le

lemma radius_beyond : 1 / 5 < radiusAt 70 := by
  rw [radiusAt, rim]
  rarith [add_one_le_exp (70 / 100)]

/-- Near the positive axis (off the axis itself). -/
lemma beyond (hp : sp p ≠ 0) (hy : rad (sp p) ≤ rim * exp (-73))
    (hq : exp (-1) ≤ p 0) : 1 / 5 < rad (x p) := by
  have hd : p ∈ domI := .inl hp
  have ht := exp_le_exp.mp (hq.trans (q_le hd))
  rw [overlap hd (r_of_nonneg hd ((exp_pos _).le.trans hq))] at ht
  rw [rad_eq_Y hp, mul_le_mul_iff_right₀ rim_pos, exp_le_exp] at hy
  have hr : 70 ≤ r p := by rarith [ht, hy]
  exact radius_beyond.trans_le ((le_radClock_iff (by rarith)).mp hr)

/-- Future cut (fold), as a time graph in physical coordinates. -/
def fold (P : Pattern) (R : ℝ) (y : V 3) : ℝ :=
  let z := (label R).symm y
  if 1 / 20 ≤ radClock z then disk P y
  else if radClock z ≤ -1 then 1 else ofI (mark z) 0

lemma fold_leg (P : Pattern) (R) (hz : 1 / 20 ≤ radClock z) :
    fold P R (label R z) = disk P (label R z) := by
  simp only [fold, Homeomorph.symm_apply_apply, ite_eq_left hz]

lemma fold_flat (P : Pattern) (R) (hz : radClock z ≤ -1) :
    fold P R (label R z) = 1 := by
  simp only [fold, Homeomorph.symm_apply_apply,
    ite_eq_right (show ¬ 1 / 20 ≤ radClock z by rarith [hz]), ite_eq_left hz]

lemma r_mark (z) : r (ofI (mark z)) = Panel.radius (mark z) := by
  rw [r, x_ofI]
  rfl

lemma t_mark (z) : t (ofI (mark z)) = Panel.time (mark z) := by
  rw [t_eq, r_mark, τ_ofI]
  exact (Panel.time_eq _).symm

lemma roof_mark (hz : -75 ≤ radClock z) :
    below (τ (ofI (mark z))) (t (ofI (mark z))) = 0 := by
  rw [τ_ofI, t_mark]
  exact Panel.roof_mark hz

lemma mark_flat (hz : radClock z ∈ Icc (-75) (-1)) : ofI (mark z) 0 = 1 := by
  have hb : Panel.tau (mark z) = -radClock z := by
    rw [Panel.tau_mark, bend_hi (by rarith [hz.2])]
  have ht : t (ofI (mark z)) = 0 := by
    rw [t_mark]
    rarith [hb, Panel.diff_mark hz.1]
  have hr : 1 / 2 ≤ r (ofI (mark z)) := by
    rw [r_mark, Panel.radius_mark hz.1, hb]
    rarith [hz.2]
  rw [q_high (ofI_mem _) hr, ht, exp_zero]

lemma fold_exact (P : Pattern) (R) (hz : radClock z ∈ Icc (-75) 1) :
    fold P R (label R z) = ofI (mark z) 0 := by
  simp only [fold, Homeomorph.symm_apply_apply]
  split
  next h =>
    rw [label_core R (by rarith [hz.2]), inner_large h, disk_core P (by rarith [hz.2]),
      Panel.mark_leg h]
  split
  · exact (mark_flat ⟨hz.1, by assumption⟩).symm
  · rfl

lemma fold_mark (P : Pattern) (R) (hz : radClock z ∈ Icc (-75) 1) :
    point (fold P R) (label R z) = ofI (mark z) := by
  rw [point, fold_exact P R hz, ← sp_mark R ⟨hz.1, by rarith [hz.2]⟩, tx_sp]

lemma fold_leg_near (P : Pattern) (R) (hz : 1 / 20 < radClock z) :
    fold P R =ᶠ[𝓝 (label R z)] disk P := by
  rw [← Homeomorph.map_nhds_eq, EventuallyEq, eventually_map]
  exact (continuous_radClock.continuousAt.eventually (le_mem_nhds hz)).mono fun _ => fold_leg P R

lemma fold_flat_near (P : Pattern) (R) (hz : radClock z < -1) :
    fold P R =ᶠ[𝓝 (label R z)] fun _ => 1 := by
  rw [← Homeomorph.map_nhds_eq, EventuallyEq, eventually_map]
  exact (continuous_radClock.continuousAt.eventually (ge_mem_nhds hz)).mono fun _ =>
    fold_flat P R

lemma fold_wide (hz : radClock z ∈ Icc (-1) (1 / 20)) :
    ∀ᶠ w in 𝓝 z, radClock w ∈ Icc (-75) 1 :=
  continuous_radClock.continuousAt.eventually (Icc_mem_nhds (by rarith [hz.1]) (by rarith [hz.2]))

lemma fold_roof (P : Pattern) (R) (hz : radClock z ∈ Icc (-1) (1 / 20)) :
    ∀ᶠ y in 𝓝 (label R z), below (τ (point (fold P R) y)) (t (point (fold P R) y)) = 0 := by
  rw [← Homeomorph.map_nhds_eq, eventually_map]
  filter_upwards [fold_wide hz] with w hw
  rw [fold_mark P R hw]
  exact roof_mark hw.1

lemma fold_point_leg (P : Pattern) (R) (hz : 1 / 20 ≤ radClock z) :
    point (fold P R) (label R z) = point (disk P) (label R z) := by
  rw [point, point, fold_leg P R hz]

lemma fold_height (P : Pattern) (R) {z} (hz : radClock z ∈ Icc (-1) (1 / 20)) :
    let p := point (fold P R) (label R z)
    r p ∈ Icc 0 1 ∧ 0 ≤ τ p ∧ 0 ≤ t p := by
  intro p
  have h := (fold_roof P R hz).self_of_nhds
  have hs : 0 ≤ τ p := h.ge.trans (below_le_left ..)
  have ht : 0 ≤ t p := h.ge.trans (below_le_right ..)
  refine ⟨⟨by rarith [hs, ht, t_eq p], ?_⟩, hs, ht⟩
  unfold p
  rw [fold_mark P R (fold_wide hz).self_of_nhds, r_mark]
  exact Panel.radius_mark_le (by rarith [hz.1]) (by rarith) hz.1 (by rarith [hz.2])

lemma fold_beyond (P : Pattern) (R) (hz : radClock z ≤ -75) (hne : label R z ≠ 0) :
    1 / 5 < rad (x (point (fold P R) (label R z))) := by
  apply beyond
  · rwa [sp_point]
  · rw [sp_point]
    exact label_tiny R hz
  · rw [point_time, fold_flat P R (by rarith [hz])]
    exact exp_le_one_iff.mpr (by rarith)

lemma fold_flat_height (P : Pattern) (R) (hz : radClock z ≤ -1) (hne : label R z ≠ 0) :
    let p := point (fold P R) (label R z)
    0 ≤ r p ∧ 0 ≤ t p := by
  intro p
  have hd : p ∈ domI := .inl (by simpa only [p, sp_point] using hne)
  have hq : p 0 = 1 := (point_time ..).trans (fold_flat P R hz)
  have ht := one_le_exp_iff.mp (hq.ge.trans (q_le hd))
  have hc := label_clock_low R ⟨by rarith, by rarith⟩ hz
  have hy : Y (label R z) ≤ 0 := by
    have hh := radClock_nonpos.mp (hc.trans (by rarith))
    rw [rad_eq_Y hne] at hh
    exact exp_le_one_iff.mp (le_of_mul_le_mul_left (by rwa [mul_one]) rim_pos)
  have e := overlap hd (r_of_nonneg hd (by rw [hq]; rarith))
  have ey : sp p = label R z := sp_point ..
  rw [ey] at e
  exact ⟨by rarith [ht, hy, e], ht⟩

lemma fold_zero (P : Pattern) (R) : fold P R 0 = 1 := by
  rw [← label_zero R]
  exact fold_flat P R ((radClock_le_iff (by rarith)).mpr (by
    rw [rad_zero]; exact (radiusAt_pos _).le))

lemma fold_ne (P : Pattern) (R) (y : V 3) : point (fold P R) y ≠ 0 := by
  by_cases hy : y = 0
  · intro hz
    have he := point_time (fold P R) y
    rw [hz, Pi.zero_apply, hy, fold_zero] at he
    exact zero_ne_one he
  exact domI_subset_X (.inl (by rwa [sp_point]))

namespace High

variable (h : High P)
include h

lemma cd_fold (R) : ContDiff ℝ ∞ (fold P R) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  obtain ⟨z, rfl⟩ := (label R).surjective y
  rcases lt_or_ge (1 / 20) (radClock z) with hh | hh
  · exact h.cd_disk.contDiffAt.congr_of_eventuallyEq (fold_leg_near P R hh)
  rcases lt_or_ge (radClock z) (-1) with hl | hl
  · exact contDiffAt_const.congr_of_eventuallyEq (fold_flat_near P R hl)
  refine ((contDiff_apply ℝ ℝ 0).comp (contDiff_ofI.comp
    (Panel.contDiff_mark.comp (cd_label_inv R)))).contDiffAt.congr_of_eventuallyEq ?_
  rw [← Homeomorph.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [fold_wide ⟨hl, hh⟩] with w hw
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using fold_exact P R hw

lemma fold_pocket (R) (hz : radClock z ≤ 1 / 20) :
    radClock (label R z) ≤ 100 * (P.T - 2) :=
  (label_clock_low R ⟨by rarith, by rarith⟩ hz).trans (by rarith [h.time])

lemma fold_between (R y) : fold P R y ∈ Icc (P.minus y) (P.plus y) := by
  obtain ⟨z, rfl⟩ := (label R).surjective y
  rcases le_total (1 / 20) (radClock z) with hh | hh
  · rw [fold_leg P R hh]
    exact h.disk_between _
  have hi : radClock (label R z) ≤ 100 * P.T := by rarith [h.fold_pocket R hh]
  rw [h.upper hi, ← h.exp_T]
  rcases le_total (radClock z) (-1) with hl | hl
  · rw [fold_flat P R hl]
    exact ⟨by rarith [h.lower hi], one_le_exp_iff.mpr (by rarith [h.time])⟩
  let p := point (fold P R) (label R z)
  have hp : p ∈ domI := .inl (by
    rw [show sp p = label R z from sp_point ..]
    exact label_ne R (clock_ne (by rarith [hl])))
  obtain ⟨⟨_, hr⟩, hs, _⟩ := fold_height P R ⟨hl, hh⟩
  have he : exp (-τ p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  exact ⟨(show _ ≤ -exp (-τ p) from by rarith [h.lower hi, he]).trans (q_ge hp),
    (q_le hp).trans (exp_le_exp.mpr (by rarith [t_eq p, hs, hr, h.time]))⟩

lemma fold_slab (hy : y ≠ 0) (hoff : fold P R y < P.plus y) :
    0 ≤ r (point (fold P R) y) ∧ 0 ≤ t (point (fold P R) y) ∧
    radClock y ≤ 100 * (P.T - 2) := by
  obtain ⟨z, rfl⟩ := (label R).surjective y
  rcases le_total (1 / 20) (radClock z) with hh | hh
  · rw [fold_leg P R hh] at hoff
    rw [fold_point_leg P R hh]
    exact h.disk_slab (by rarith [hh, label_clock_high R hh]) hoff
  rcases le_total (radClock z) (-1) with hl | hl
  · have hhgt := fold_flat_height P R hl hy
    exact ⟨hhgt.1, hhgt.2, h.fold_pocket R hh⟩
  have hhgt := fold_height P R ⟨hl, hh⟩
  exact ⟨hhgt.1.1, hhgt.2.2, h.fold_pocket R hh⟩

lemma fold_front (R) (hz : -1 ≤ radClock z) :
    r (point (fold P R) (label R z)) ≤ leg := by
  rcases le_total (1 / 20) (radClock z) with hh | hh
  · rw [fold_point_leg P R hh]
    exact h.disk_radius _
  exact (fold_height P R ⟨hz, hh⟩).1.2.trans (by rarith)

omit h in
lemma across_one {g : Fabric} (hg : Base g) (y) :
    Across g (fun _ => 1) y := by
  have hn : point (fun _ => 1) y ≠ 0 := fun he =>
    one_ne_zero (congrArg (fun p : V 4 => p 0) he)
  rw [Across, Rising]
  unfold offset
  rw [fderiv_sub_const]
  exact rising_time.mpr (hg.good _ hn).temporal

lemma across_fold {g : Fabric} (hg : Base g) (hu : P.Upright (met g)) (R y) :
    Across g (fold P R) y := by
  obtain ⟨z, rfl⟩ := (label R).surjective y
  rcases lt_or_ge (1 / 20) (radClock z) with hh | hh
  · exact (h.across_disk hg hu _).congr (fold_leg_near P R hh)
  rcases lt_or_ge (radClock z) (-1) with hl | hl
  · exact (across_one hg _).congr (fold_flat_near P R hl)
  have hp : point (fold P R) (label R z) ∈ domI := .inl (by
    rw [sp_point]
    exact label_ne R (clock_ne (by rarith [hl])))
  have hi := x_small (h.fold_front R hl)
  have hs := up_τ hg hp (hi.le.trans (by norm_num))
  have ht := up_t hg hp (fold_height P R ⟨hl, hh⟩).1.1
  exact (hs.below ht).across ((h.cd_fold R).differentiable (by simp) _) (fold_roof P R ⟨hl, hh⟩)

/-! ## Vertical regions -/

lemma past_side (hp : p 0 ≤ disk P (sp p)) :
    p ∈ domI ∧ rad (x p) < 0.134 := by
  have hd := disk_mem P (sp p)
  have hpd : p ∈ domI := hd.imp (by rw [sp_point]; exact id) (fun hq => hp.trans_lt hq)
  exact ⟨hpd, (rad_mono hpd hd (sp_point ..).symm hp).trans_lt (x_small (h.disk_radius _))⟩

lemma before_seam (hne : sp p ≠ 0) (hq : p 0 ∈ Ico (fold P R (sp p)) (P.plus (sp p))) :
    rim ≤ rad (x p) ∧ t p ∈ Ico 0 P.T := by
  obtain ⟨hr, ht, hy⟩ := h.fold_slab hne (hq.1.trans_lt hq.2)
  have hp : p ∈ domI := .inl hne
  have hb : point (fold P R) (sp p) ∈ domI := .inl (by rwa [sp_point])
  have h₀ := le_trans (by rarith : (-75 : ℝ) ≤ 0) hr
  have hr' := hr.trans (r_mono hb hp (sp_point ..) hq.1 h₀)
  refine ⟨radClock_nonneg.mp hr', ht.trans (t_mono hb hp (sp_point ..) hq.1 h₀), ?_⟩
  rcases le_or_gt (1 / 2) (r p) with ha | ha
  · have hq' := hq.2.trans_le (h.plus_le _)
    rwa [q_high hp ha, ← h.exp_T, exp_lt_exp] at hq'
  rw [radClock_le_iff (by rarith [h.time]), ← rI_le_iff hne] at hy
  rw [overlap hp (by rarith [hr']), Y]
  rarith [ha, hy]

lemma slab_top (hp : p ∈ domI) (hr : rim ≤ rad (x p)) (ht : t p ≤ P.T) :
    sp p ≠ 0 ∧ rad (sp p) < P.B ∧ p 0 ≤ P.plus (sp p) ∧
      (p 0 = P.plus (sp p) → t p = P.T) := by
  have hr' : 0 ≤ r p := radClock_nonneg.mpr hr
  have h₀ : -75 ≤ r p := by rarith [hr']
  have hne := high_ne hp h₀
  have hb : rad (sp p) < P.B := by
    apply h.inner
    rw [radClock_le_iff (by rarith [h.time]), ← rI_le_iff hne]
    rw [overlap hp h₀, Y] at ht
    rarith [ht, hr']
  rw [h.plus_inner hb.le, ← h.exp_T]
  have hq := q_le hp
  exact ⟨hne, hb, hq.trans (exp_le_exp.mpr ht),
    fun he => ht.antisymm (exp_le_exp.mp (he.ge.trans hq))⟩

lemma outer_label (hz : 2 * P.B ≤ rad (label R z)) : 1 < radClock z :=
  lt_of_not_ge fun hl =>
    (h.outer_clock hz).not_ge
      ((label_clock_low R ⟨by rarith, by rarith⟩ hl).trans (by rarith [h.time]))

lemma fold_outer (R) (hy : 2 * P.B ≤ rad y) : fold P R y = P.plus y := by
  obtain ⟨z, rfl⟩ := (label R).surjective y
  rw [fold_leg P R (by rarith [h.outer_label hy]), (h.disk_outer hy).2]

end High

/-! ## Matching -/

open World.Panel (invert)

/-- Fold meets the top of the E panel. -/
lemma fold_top (P : Pattern) (R) (hz : radClock z ∈ Icc (-75) (-(1 / 20))) :
    point (fold P R) (label R z) = ofE (tx 0 (invert z)) := by
  rw [fold_mark P R ⟨hz.1, by rarith [hz.2]⟩, Panel.mark_top hz.1 hz.2, ofE]

lemma fold_invert (P : Pattern) (R) {w : V 3}
    (hw : rad w ∈ Icc (radiusAt (1 / 20)) (1 / 5)) :
    point (fold P R) (label R (invert w)) = ofE (tx 0 w) := by
  have hl := (le_radClock_iff (by rarith)).mpr hw.1
  have hu := Panel.radClock_lt_of_small hw.2
  have hc : radClock w ∈ Icc (-75) 75 := ⟨by rarith [hl], hu.le⟩
  have hz : radClock (invert w) ∈ Icc (-75) (-(1 / 20)) := by
    rw [Panel.radClock_invert hc]
    exact ⟨by rarith [hu], by rarith [hl]⟩
  rw [fold_top P R hz, Panel.invert_invert hc]

lemma launch_core {z : V 3} (hz : rad z ≤ 0.1323) : radClock z < 6 := by
  have hh : 0.1323 < radiusAt 6 := by
    rw [radiusAt, rim]
    linarith only [add_one_le_exp (6 / 100)]
  exact lt_of_not_ge fun hc => (hz.trans_lt hh).not_ge ((le_radClock_iff (by rarith)).mp hc)

lemma end_labels (hR : 1 < R) (hz : R ≤ rad z) :
    ∀ᶠ w in 𝓝 z, outer R w = w ∧ label R w = w := by
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_ge_nhds
    (show 9 / 10 * R + 1 / 20 < rad z by rarith [hR, hz]))] with w hw
  have hc : 1 / 20 ≤ radClock w := by
    rw [le_radClock_iff (by rarith)]
    exact (radiusAt_strictMono.monotone (by rarith : (1 : ℝ) / 20 ≤ leg)).trans
      (leg_fifth.trans (by rarith [hw, hR]))
  rw [label_leg R hc, outer_far R hw]
  exact ⟨rfl, rfl⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Cuts.Make
