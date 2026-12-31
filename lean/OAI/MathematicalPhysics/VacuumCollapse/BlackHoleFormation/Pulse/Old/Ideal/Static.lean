module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Profiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Boundary

/-!
# The AP shot through the static end (VI §JC2)

Goal: put a late ingoing surface of the old solution into AP gauge,
starting with the exact static portion. We use two copies of SB's
static double-null (DN) chart; these are adapted respectively to
the past and future null infinities, and meet along the horizontal
(isotropic) seam.

* `Shot` parameters: how late, how to scale, how to rotate.
* `fly` (a "flight"): a coordinate map into AP coordinates.
* `Dom.pull_model`: metric identity; implies nondegeneracy.
  Combined with `Dom.inj` this gives the chart with inverse `land`.
* `lower_cover`, `tail_cover`: AP coverage on the old past.
  `seamNear`: compatibility of the past and future charts
  along the horizontal slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## The two expressions for advanced time

Unscaled, with the old seam (the horizontal isotropic slice)
not yet cut off. On that seam the expressions agree; this allows
us to use one AP coordinate system on both parts of the ingress.
-/

section
open SmoothBranching.Static SmoothBranching.Static.Raw

/-- Advanced time (up to scaling and time origin) on the old past.
Label of a surface of fixed isotropic radius parameter. -/
def tick (ρ : ℝ) : ℝ := Static.Raw.star 1 (areal 1 ρ)

/-- Advanced time on the old future, a function of the label y. -/
def advanced (y : ℝ) : ℝ := 2 * Static.Raw.star 1 (1 / y)

def largeR := Ioi (20000 * (1 : ℝ))
def smallY := Ioo 0 ((1 : ℝ) / 2)

variable {ρ : ℝ} {x : V 3} {p : V 4} {y : ℝ}

lemma outer : Outer 1 x ↔ rad x ∈ largeR := and_iff_right zero_le_one

lemma large_pos (h : ρ ∈ largeR) : 0 < ρ :=
  (mul_pos (by norm_num) zero_lt_one).trans h

lemma large_iso (h : ρ ∈ largeR) : GoodIso 1 ρ := by
  rw [GoodIso, abs_of_pos (large_pos h), abs_one]
  exact lt_trans (by norm_num) h

lemma star_cd {r} (hr : GoodR 1 r) : ContDiffAt ℝ ∞ (Raw.star 1) r :=
  (contDiffAt_id.add (contDiffAt_const.mul
    ((contDiffAt_id.sub contDiffAt_const).log hr.star_ne))).add contDiffAt_const

lemma tick_cd (h : ρ ∈ largeR) : ContDiffAt ℝ ∞ tick ρ := by
  have ha : ContDiffAt ℝ ∞ (areal 1) ρ := by
    unfold areal
    have ne := (large_pos h).ne'
    fun_prop (disch := positivity)
  exact (star_cd (large_iso h).areal_good).comp ρ ha

lemma tick_mono : StrictMonoOn tick largeR := by
  refine mono_deriv (convex_Ioi _) fun ρ h => ?_
  have hr := large_iso h
  exact ⟨_, hr.areal_good.d_star.comp _ (d_areal 1 hr.ne),
    mul_pos (inv_pos.mpr hr.areal_good.pos) hr.one_sub_sq⟩

lemma tick_top : Tendsto tick atTop atTop := by
  have ha : Tendsto (areal 1) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ h
    exact le_mul_of_one_le_right h.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  apply tendsto_atTop_add_const_right
  apply ha.atTop_add_atTop
  apply Tendsto.const_mul_atTop (by rarith)
  exact Real.tendsto_log_atTop.comp (ha.atTop_add tendsto_const_nhds)

lemma small_pos (h : y ∈ smallY) : 0 < 1 - 2 * y := by rarith [h.2]

lemma small_good (h : y ∈ smallY) : GoodR 1 (1 / y) :=
  good_of_gt zero_le_one ((lt_div_iff₀ h.1).mpr (by rarith [h.2]))

lemma advanced_cd (h : y ∈ smallY) : ContDiffAt ℝ ∞ advanced y := by
  have hi : ContDiffAt ℝ ∞ (fun y : ℝ => 1 / y) y :=
    contDiffAt_const.div contDiffAt_id h.1.ne'
  exact contDiffAt_const.mul ((star_cd (small_good h)).comp _ hi)

lemma advanced_deriv (h : y ∈ smallY) :
    HasDerivAt advanced (-(2 / ((1 - 2 * y) * y ^ 2))) y := by
  have hi := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id' y) h.1.ne'
  refine (((small_good h).d_star.comp _ hi).const_mul 2).congr_deriv ?_
  rw [H, one_div, div_inv_eq_mul, mul_one]
  rw [← div_div]
  rarith

lemma adv_neg (h : y ∈ smallY) : deriv advanced y < 0 := by
  rw [(advanced_deriv h).deriv, neg_lt_zero]
  have := small_pos h
  have := h.1
  positivity

lemma adv_anti : StrictAntiOn advanced smallY :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun _ h => (advanced_cd h).continuousAt.continuousWithinAt)
    fun _ h => adv_neg (interior_subset h)

lemma small_zone (hp : Zone 1 p) (h : 0 < Far.y p) : Far.y p ∈ smallY :=
  ⟨h, by rarith [hp.H_unit]⟩

def north : V 3 := Pi.single 0 1

lemma north_rad : rad north = 1 := by simp [rad, north]

lemma radius {n : V 3} (hρ : 0 < ρ) (hn : rad n = 1) : rad (ρ • n) = ρ := by
  rw [rad_smul, abs_of_pos hρ, hn, mul_one]

lemma angle {n : V 3} (hρ : 0 < ρ) (hn : rad n = 1) : dir (ρ • n) = n := by
  rw [dir_smul hρ, dir_eq hn]

lemma outer_rad {n : V 3} (hρ : ρ ∈ largeR) (hn : rad n = 1) : Outer 1 (ρ • n) :=
  outer.mpr (by rwa [radius (large_pos hρ) hn])

/-- y on the seam. -/
def stamp (ρ : ℝ) : ℝ := F 1 (ρ • north) / ρ

lemma stamp_rad (hx : Outer 1 x) : stamp (rad x) = F 1 x / rad x := by
  rw [stamp, F_eq (radius hx.rad_pos north_rad)]

lemma y_bottom (hx : Outer 1 x) : Far.y (bottom 1 x) = stamp (rad x) := by
  rw [stamp_rad hx, y_ratio hx.bottom_zone.sp_ne, sp_bottom, bottom_zero]

lemma stamp_small (h : ρ ∈ largeR) : stamp ρ ∈ smallY := by
  have hx := outer_rad h north_rad
  rw [← radius (large_pos h) north_rad, ← y_bottom hx]
  exact small_zone hx.bottom_zone (Far.y_pos.mpr hx.F_pos)

lemma stamp_agree (h : ρ ∈ largeR) : advanced (stamp ρ) = tick ρ := by
  have he := (outer_rad h north_rad).starF
  rw [ret, radius (large_pos h) north_rad] at he
  rw [advanced, stamp, one_div, inv_div, he, tick]
  rarith

lemma stamp_anti : StrictAntiOn stamp largeR := by
  intro x hx y hy hlt
  apply (adv_anti.lt_iff_gt (stamp_small hx) (stamp_small hy)).mp
  rw [stamp_agree hx, stamp_agree hy]
  exact tick_mono hx hy hlt

lemma stamp_tendsto : Tendsto stamp atTop (𝓝 0) := by
  have hv : Tendsto (fun x : ℝ => (21 / 10) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have he : ∀ᶠ x in atTop, x ∈ largeR := eventually_gt_atTop _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (he.mono fun _ hx => (stamp_small hx).1.le)
    (he.mono fun _ hx => div_le_div_of_nonneg_right
      (outer_rad hx north_rad).F_bounds.2.le (large_pos hx).le)

/-- Horizontal cutoff at seam height. -/
lemma stamp_le (hx : Outer 1 x) (h : ρ ∈ largeR) :
    rad x * stamp ρ ≤ F 1 x ↔ rad x ≤ ρ := by
  rw [mul_comm, ← le_div_iff₀ hx.rad_pos, ← stamp_rad hx]
  exact stamp_anti.le_iff_ge h (outer.mp hx)

lemma stamp_eq (hx : Outer 1 x) (h : ρ ∈ largeR) :
    rad x * stamp ρ = F 1 x ↔ rad x = ρ := by
  rw [mul_comm, ← eq_div_iff hx.rad_pos.ne', ← stamp_rad hx,
    stamp_anti.eq_iff_eq h (outer.mp hx)]

lemma areal_pos (h : ρ ∈ largeR) : 0 < areal 1 ρ :=
  (large_iso h).areal_pos (large_pos h)

lemma r_pos (hp : Zone 1 p) (hy : 0 < Far.y p) : 0 < r 1 p :=
  div_pos hp.L_pos hy

lemma bulk (hp : Zone 1 p) (hy : 0 < Far.y p) : Bulk 1 p :=
  ⟨hp, (Far.y_pos.mp hy).ne'⟩

lemma r_star (hp : Bulk 1 p) :
    Raw.star 1 (r 1 p) = (advanced (Far.y p) + tick (rad (sp p))) / 2 := by
  rw [hp.star_r, advanced, tick, ret]
  rarith

/-- At fixed advanced time on the future side. -/
lemma r_lt {q : V 4} (hp : Zone 1 p) (hq : Zone 1 q) (hy : 0 < Far.y p)
    (he : Far.y p = Far.y q) :
    r 1 p < r 1 q ↔ rad (sp p) < rad (sp q) := by
  have hb := bulk hp hy
  have hy' := he ▸ hy
  have hc := bulk hq hy'
  rw [← (star_mono zero_le_one).lt_iff_lt (hb.r_good.bound (r_pos hp hy))
    (hc.r_good.bound (r_pos hq hy')), r_star hb, r_star hc, he,
    div_lt_div_iff_of_pos_right (by rarith), add_lt_add_iff_left]
  exact tick_mono.lt_iff_lt (outer.mp hp.outer) (outer.mp hq.outer)

end

/-!
## The AP shot

We now put in the intended origin and scale of advanced time
and the scale of the whole metric, and the rotation of the AP angle.
For now we leave all choices independent (except that we specify
the time origin by a cut point on the old isotropic initial slice).
-/

section
open SmoothBranching.Static SmoothBranching.Static.Raw

structure Turn where
  O : Mat 3 3
  orth : Oᵀ * O = 1

namespace Turn
variable (t : Turn)

/-- From AP angles to old angles. -/
def act : V 3 →L[ℝ] V 3 := matCL _ _ t.O

def rev : V 3 →L[ℝ] V 3 := matCL _ _ t.Oᵀ

@[simp] lemma act_rev (x) : t.act (t.rev x) = x := by
  change t.O *ᵥ t.Oᵀ *ᵥ x = x
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp t.orth, Matrix.one_mulVec]

@[simp] lemma rev_act (x) : t.rev (t.act x) = x := by
  change t.Oᵀ *ᵥ t.O *ᵥ x = x
  rw [Matrix.mulVec_mulVec, t.orth, Matrix.one_mulVec]

@[simp] lemma dot_act (x y) : t.act x ⬝ᵥ t.act y = x ⬝ᵥ y := by
  change (t.O *ᵥ x) ⬝ᵥ t.O *ᵥ y = x ⬝ᵥ y
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, t.orth, Matrix.one_mulVec]

@[simp] lemma dot_rev (x y) : t.rev x ⬝ᵥ t.rev y = x ⬝ᵥ y := by
  rw [← t.dot_act, act_rev, act_rev]

@[simp] lemma rad_act (x) : rad (t.act x) = rad x := by
  rw [rad, dot_act]; rfl

@[simp] lemma rad_rev (x) : rad (t.rev x) = rad x := by
  rw [rad, dot_rev]; rfl

lemma dir_act (x) : dir (t.act x) = t.act (dir x) := by
  rw [dir, dir, rad_act, map_smul]

end Turn

/-- Cut departing ℐ⁻ and crossing the horizontal slice at
isotropic radius `J`. In AP gauge we set v = 0 there. -/
structure Shot where
  J : ℝ
  large : J ∈ largeR
  ε : ℝ
  pos : 0 < ε
  t : Turn

inductive Side | past | future

namespace Shot

open Side
variable (s : Shot)

def e : ℝ := stamp s.J

def seam : ℝ := (s.ε * areal 1 s.J)⁻¹

def shift (τ : ℝ) : ℝ := s.ε * (τ - tick s.J)

def low (ρ : ℝ) : ℝ := s.shift (tick ρ)
def high (y : ℝ) : ℝ := s.shift (advanced y)

def v : Side → V 4 → ℝ
  | past, p => s.low (rad (sp p))
  | future, p => s.high (Far.y p)

def w (p : V 4) : ℝ := Far.y p / L 1 p / s.ε

/-- From either DN chart to AP. -/
def fly (i : Side) (p : V 4) : V 4 :=
  ap (s.v i p) (s.w p) (s.t.rev (ang p))

structure Dom (i : Side) (p : V 4) : Prop where
  zone : Zone 1 p
  sign : i = future → 0 < Far.y p
  lt : s.w p < 2

def land (i : Side) : V 4 → V 4 := Function.invFunOn (s.fly i) {p | s.Dom i p}

variable {p : V 4} {x : V 3} {ρ y : ℝ} {i : Side}

lemma J_pos : 0 < s.J := large_pos s.large
lemma e_small : s.e ∈ smallY := stamp_small s.large
lemma seam_pos : 0 < s.seam :=
  inv_pos.mpr (mul_pos s.pos (areal_pos s.large))

lemma low_mono : StrictMonoOn s.low largeR := fun _ hx _ hy h =>
  mul_lt_mul_of_pos_left (sub_lt_sub_right (tick_mono hx hy h) _) s.pos

lemma high_anti : StrictAntiOn s.high smallY := fun _ hx _ hy h =>
  mul_lt_mul_of_pos_left (sub_lt_sub_right (adv_anti hx hy h) _) s.pos

lemma low_cd (h : ρ ∈ largeR) : ContDiffAt ℝ ∞ s.low ρ :=
  contDiffAt_const.mul ((tick_cd h).sub contDiffAt_const)

lemma high_cd (h : y ∈ smallY) : ContDiffAt ℝ ∞ s.high y :=
  contDiffAt_const.mul ((advanced_cd h).sub contDiffAt_const)

lemma high_deriv (h : y ∈ smallY) :
    HasDerivAt s.high (s.ε * (-(2 / ((1 - 2 * y) * y ^ 2)))) y :=
  ((advanced_deriv h).sub_const _).const_mul _

@[simp] lemma low_J : s.low s.J = 0 := by simp [low, shift]

@[simp] lemma high_e : s.high s.e = 0 := by
  simp [high, shift, e, stamp_agree s.large]

lemma low_eq (h : ρ ∈ largeR) : s.low ρ = 0 ↔ ρ = s.J := by
  rw [← s.low_J, s.low_mono.eq_iff_eq h s.large]

lemma high_eq (h : y ∈ smallY) : s.high y = 0 ↔ y = s.e := by
  rw [← s.high_e, s.high_anti.eq_iff_eq h s.e_small, eq_comm]

lemma low_le (h : ρ ∈ largeR) : s.low ρ ≤ 0 ↔ ρ ≤ s.J := by
  rw [← s.low_J]
  exact s.low_mono.le_iff_le h s.large

lemma high_le (h : y ∈ smallY) : s.high y ≤ 0 ↔ s.e ≤ y := by
  rw [← s.high_e]
  exact s.high_anti.le_iff_ge h s.e_small

lemma low_surj (h : ρ ∈ largeR) {v} (hv : s.low ρ ≤ v) : ∃ x, ρ ≤ x ∧ s.low x = v := by
  apply intermediate_value_Ici
  · exact fun _ hx => (s.low_cd (lt_of_lt_of_le h (mem_Ici.mp hx))).continuousAt.continuousWithinAt
  · exact Tendsto.const_mul_atTop s.pos (tick_top.atTop_add (tendsto_const_nhds (x := -tick s.J)))
  · exact hv

lemma w_cd (hp : Zone 1 p) : ContDiffAt ℝ ∞ s.w p :=
  ((Far.contDiffAt_y hp.sp_ne).div hp.L_smooth.cd hp.L_pos.ne').div_const _

lemma w_r (p) : s.w p = (s.ε * r 1 p)⁻¹ := by
  rw [w, r, mul_inv_rev, inv_div, div_eq_mul_inv (Far.y p / _)]

lemma w_pos (hp : Zone 1 p) : 0 < s.w p ↔ 0 < Far.y p := by
  rw [w, div_pos_iff_of_pos_right s.pos, div_pos_iff_of_pos_right hp.L_pos]

lemma w_nonneg (hp : Zone 1 p) : 0 ≤ s.w p ↔ 0 ≤ Far.y p := by
  rw [w, le_div_iff₀ s.pos, zero_mul, le_div_iff₀ hp.L_pos, zero_mul]

lemma w_zero (hp : Zone 1 p) : s.w p = 0 ↔ Far.y p = 0 := by
  simp [w, s.pos.ne', hp.L_pos.ne']

lemma w_fall {q} (hp : Zone 1 p) (hq : Zone 1 q) (hy : 0 < Far.y p)
    (he : Far.y p = Far.y q) :
    s.w p < s.w q ↔ rad (sp q) < rad (sp p) := by
  have hy' : 0 < Far.y q := he ▸ hy
  rw [w_r, w_r, inv_lt_inv₀ (mul_pos s.pos (r_pos hp hy)) (mul_pos s.pos (r_pos hq hy')),
    mul_lt_mul_iff_right₀ s.pos, r_lt hq hp hy' he.symm]

lemma w_eq {q} (hp : Zone 1 p) (hq : Zone 1 q) (hy : 0 < Far.y p)
    (he : Far.y p = Far.y q) :
    s.w p = s.w q ↔ rad (sp p) = rad (sp q) := by
  rw [le_antisymm_iff, le_antisymm_iff (a := rad _),
    ← not_lt, ← not_lt, s.w_fall hp hq hy he,
    s.w_fall hq hp (he ▸ hy) he.symm, not_lt, not_lt, and_comm]

lemma bottom_v (i) (hx : Outer 1 x) :
    s.v i (bottom 1 x) = s.low (rad x) := by
  cases i with
  | past => rw [v, sp_bottom]
  | future => rw [v, y_bottom hx, high, stamp_agree (outer.mp hx)]; rfl

lemma seam_fly (i j) (hx : Outer 1 x) :
    s.fly i (bottom 1 x) = s.fly j (bottom 1 x) := by
  rw [fly, fly, s.bottom_v _ hx, s.bottom_v _ hx]

lemma seam_w (he : rad x = s.J) : s.w (bottom 1 x) = s.seam := by
  have hx : Outer 1 x := outer.mpr (he.symm ▸ s.large)
  rw [w_r, hx.r_bottom, he]; rfl

@[simp] lemma fly_time : s.fly i p 0 = s.v i p := rfl

lemma dom_past (hp : Zone 1 p) (hw : s.w p < 2) : s.Dom past p :=
  ⟨hp, nofun, hw⟩

lemma dom_future (hp : Zone 1 p) (hy : 0 < Far.y p) (hw : s.w p < 2) : s.Dom future p :=
  ⟨hp, fun _ => hy, hw⟩

namespace Dom
variable {s : Shot}

lemma ev (h : s.Dom i p) : ∀ᶠ q in 𝓝 p, s.Dom i q := by
  have hy : ∀ᶠ q in 𝓝 p, i = future → 0 < Far.y q := by
    cases i
    · exact Eventually.of_forall fun _ => nofun
    · exact ((Far.contDiffAt_y (k := 0) h.zone.sp_ne).continuousAt.eventually
        (lt_mem_nhds (h.sign rfl))).mono fun _ h _ => h
  filter_upwards [h.zone.eventually, hy,
    (s.w_cd h.zone).continuousAt.eventually (gt_mem_nhds h.lt)]
  exact fun _ => Dom.mk

lemma y_small (h : s.Dom future p) : Far.y p ∈ smallY := small_zone h.zone (h.sign rfl)

lemma unit (h : s.Dom i p) : rad (s.t.rev (ang p)) = 1 :=
  (s.t.rad_rev _).trans (rad_dir h.zone.sp_ne)

lemma fly_W (h : s.Dom i p) : W (s.fly i p) = s.w p := W_ap _ h.lt h.unit

lemma fly_N (h : s.Dom i p) : N (s.fly i p) = s.t.rev (ang p) := N_ap _ h.lt h.unit

lemma fly_lt (h : s.Dom i p) : W (s.fly i p) < 2 := h.fly_W.symm ▸ h.lt

lemma fly_cd (h : s.Dom i p) : ContDiffAt ℝ ∞ (s.fly i) p := by
  refine cd_apAt ?_ (s.w_cd h.zone) (s.t.rev.contDiff.contDiffAt.comp _ (ang_cd h.zone.sp_ne))
  cases i
  · exact (s.low_cd h.zone.outer.2).comp (f := rad ∘ sp) p
      ((contDiffAt_rad h.zone.sp_ne).comp _ contDiff_sp.contDiffAt)
  · exact (s.high_cd h.y_small).comp _ (Far.contDiffAt_y h.zone.sp_ne)

lemma fly_diff (h : s.Dom i p) : DifferentiableAt ℝ (s.fly i) p :=
  h.fly_cd.differentiableAt (by simp)

lemma d_fly_v (h : s.Dom i p) (ξ) :
    fderiv ℝ (s.fly i) p ξ 0 = fderiv ℝ (s.v i) p ξ :=
  eval_time h.fly_diff (Eventually.of_forall fun _ => rfl) ξ

lemma d_fly_W (h : s.Dom i p) (ξ) :
    fderiv ℝ W (s.fly i p) (fderiv ℝ (s.fly i) p ξ) = fderiv ℝ s.w p ξ :=
  eval_chain (diff_W h.fly_lt) h.fly_diff (h.ev.mono fun _ h => h.fly_W) ξ

lemma d_fly_N (h : s.Dom i p) (ξ) :
    fderiv ℝ N (s.fly i p) (fderiv ℝ (s.fly i) p ξ) = s.t.rev (fderiv ℝ ang p ξ) := by
  rw [eval_chain (h := s.t.rev ∘ ang) (diff_N h.fly_lt) h.fly_diff (h.ev.mono fun _ h => h.fly_N),
    fderiv_comp p s.t.rev.differentiableAt ((ang_cd h.zone.sp_ne).differentiableAt (by simp)),
    s.t.rev.fderiv]
  rfl

end Dom
end Shot

end

/-!
## Flight from double-null to AP

We compute with the unphysical metrics. This has the advantage
that the past flight map, which we need up to and even across
old incoming Scri, always satisfies exactly the same identities.
The future one is used here only at physical points.
-/

namespace Shot

open SmoothBranching.Static SmoothBranching.Static.Raw Side SmoothBranching.Coord
variable {p : V 4} {i : Side} (s : Shot)

private def dU (p ξ : V 4) : ℝ := fderiv ℝ (ret 1 ∘ sp) p ξ

private def dy (p ξ : V 4) : ℝ := (Far.dy p ⬝ᵥ ξ)

private lemma dw (hp : Zone 1 p) (ξ) : fderiv ℝ s.w p ξ =
    (1 - 2 * (Far.y p / L 1 p)) *
      ((Far.y p / L 1 p) ^ 2 / 2 * dU p ξ + dy p ξ / ((1 - 2 * Far.y p) * (L 1 p) ^ 2)) / s.ε := by
  have hd := DA.ofCd (f := fun q => Far.y q / L 1 q)
    ((Far.contDiffAt_y hp.sp_ne).div hp.L_smooth.cd hp.L_pos.ne') ξ
  rw [show fderiv ℝ s.w p ξ = _ from (hd.div_const s.ε).eq, hp.d_y_div_L, Far.fderiv_y, mul_one]
  rfl

-- One factor vanishes for each choice of side.
-- Their product is exactly what we need in the metric pullback.

private lemma dv {s : Shot} (hp : s.Dom i p) (ξ) :
    let u := fderiv ℝ (s.v i) p ξ
    (u + s.ε * dU p ξ) *
      ((Far.y p) ^ 2 * u + 2 * s.ε * (dy p ξ / (1 - 2 * Far.y p))) = 0 := by
  dsimp only
  cases i
  · apply mul_eq_zero_of_left
    have hr : DA p ξ (ret 1 ∘ sp) (dU p ξ) :=
      DA.ofDiff (hp.zone.outer.da_U ξ).diff ξ
    have he : s.v past = fun p => s.ε * (- (ret 1 ∘ sp) p - tick s.J) := by
      funext q; simp [v, low, shift, tick, ret]
    rw [he, ((DA.const s.ε).mul (hr.neg.sub (DA.const _))).eq]
    rarith
  · apply mul_eq_zero_of_right
    have hd : DA p ξ Far.y (dy p ξ) := da_y hp.zone.sp_ne ξ
    rw [show fderiv ℝ (s.v future) p ξ = _ from (hd.unary (s.high_deriv hp.y_small)).eq,
      ← div_div, div_eq_mul_inv]
    rarith [mul_inv_cancel₀ (pow_ne_zero 2 hp.y_small.1.ne') *
      (s.ε * (dy p ξ / (1 - 2 * Far.y p)))]

private lemma radial {v u y ε l D b : ℝ} (h : ε ≠ 0)
    (hv : (v + ε * u) * (y ^ 2 * v + 2 * ε * b) = 0) :
    let w := y / l / ε
    let dw := D * ((y / l) ^ 2 / 2 * u + b / l ^ 2) / ε;
    -(w ^ 2 * D) * v * v - (v * dw + v * dw) = l⁻¹ ^ 2 * (2 * D * u * b) := by
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  rw [div_eq_mul_inv b, ← inv_pow]
  rarith [hv * (l⁻¹ ^ 2 * D),
    (congrArg (· ^ 2) (mul_inv_cancel₀ h)) * ((y / l) ^ 2 * D * v ^ 2),
    mul_inv_cancel₀ h * (ε * v * D * ((y / l) ^ 2 / 2 * u + b * l⁻¹ ^ 2))]

private lemma radial_apply {s : Shot} (hp : s.Dom i p) (ξ) :
    let v := fderiv ℝ (s.v i) p ξ
    let dw := fderiv ℝ s.w p ξ;
    -((s.w p) ^ 2 * (1 - 2 * s.ε * s.w p)) * v * v - (v * dw + v * dw) =
      (L 1 p)⁻¹ ^ 2 * (2 * (1 - 2 * (Far.y p / L 1 p)) * dU p ξ *
        (dy p ξ / (1 - 2 * Far.y p))) := by
  dsimp only
  rw [s.dw hp.zone, ← div_div (dy p ξ), w, mul_assoc 2, mul_div_cancel₀ _ s.pos.ne']
  exact radial s.pos.ne' (dv hp ξ)

namespace Dom
variable [Static.API] {s : Shot}

lemma pull_model (hp : s.Dom i p) :
    pullback (s.fly i) (model s.ε) p = (L 1 p)⁻¹ ^ 2 • h 1 p := by
  have hz := hp.zone.zoneFacts
  refine bil_ext_self ((model_symm _ _).pull _) (hz.metric.isSymm.smul _) (fun ξ => ?_)
  rw [bil_pull, model_schwarz, hp.fly_W, hp.d_fly_v, hp.d_fly_W, hp.d_fly_N, Turn.dot_rev,
    radial_apply hp ξ, smul_bil, hz.bil_h, dU, (hp.zone.outer.da_U ξ).eq, hp.zone.lap_eq, dy]
  rw [mul_one]
  rarith [(congrArg (· ^ 2) (inv_mul_cancel₀ hp.zone.L_pos.ne')) *
    (fderiv ℝ ang p ξ ⬝ᵥ fderiv ℝ ang p ξ)]

private lemma det (hp : s.Dom i p) :
    (jacmat (s.fly i) p).det ≠ 0 ∧ (model s.ε (s.fly i p)).det ≠ 0 := by
  rw [← det_pull, hp.pull_model]
  exact (hp.zone.zoneFacts.metric.smul (pow_ne_zero 2 (inv_ne_zero hp.zone.L_pos.ne'))).det_ne

lemma chart (hp : s.Dom i p) : Chart ∞ (s.fly i) p :=
  ⟨by norm_num, hp.ev.mono fun _ h => h.fly_cd, hp.det.1⟩

end Dom

/-- Strict increase on vertical lines; used for the global past inverse,
including through old Scri, and also for orientation. -/
lemma w_vertical (hp : Zone 1 p) : 0 < fderiv ℝ s.w p (tx 1 0) := by
  have hy := hp.H_unit
  have hy' := hp.H_ren
  rw [mul_one] at hy hy'
  rw [mul_div_assoc] at hy'
  have ht : Far.dt p ⬝ᵥ tx 1 0 = 0 := by simp [Far.dt_dot hp.sp_ne]
  rw [s.dw hp, dU, (hp.outer.da_U _).eq, dy, Far.dy_dot hp.sp_ne, ht]
  simp only [mul_zero, zero_add, tx_zero, add_zero, mul_one]
  have := hp.L_pos
  have := s.pos
  positivity

lemma w_mono {x : V 3} (hx : Outer 1 x) :
    StrictMonoOn (fun z => s.w (tx z x)) (Ioo (-1 / 4) (9 / 4)) := by
  refine mono_deriv (convex_Ioo _ _) fun z hz => ?_
  have hp : Zone 1 (tx z x) := ⟨by rwa [sp_tx], hz⟩
  refine ⟨_, hasDerivAt_tx_left ((s.w_cd hp).differentiableAt (by simp)), ?_⟩
  simpa only [tx_single_zero, pd] using s.w_vertical hp

namespace Dom

variable {s : Shot}

lemma inj (hp : s.Dom i p) {q} (hq : s.Dom i q) (he : s.fly i p = s.fly i q) : p = q := by
  have hv : s.v i p = s.v i q := by rw [← fly_time, he, fly_time]
  have hw : s.w p = s.w q := by rw [← hp.fly_W, he, hq.fly_W]
  have hn : ang p = ang q := by
    rw [← s.t.act_rev (ang p), ← hp.fly_N, he, hq.fly_N, Turn.act_rev]
  have hr : rad (sp p) = rad (sp q) := by
    cases i with
    | past => exact s.low_mono.injOn hp.zone.outer.2 hq.zone.outer.2 hv
    | future =>
      exact (s.w_eq hp.zone hq.zone hp.y_small.1
        (s.high_anti.injOn hp.y_small hq.y_small hv)).mp hw
  have hx : sp p = sp q := by
    rw [← rad_smul_dir (sp p), hr, show dir (sp p) = _ from hn, ang, rad_smul_dir]
  have ht := (s.w_mono hp.zone.outer).injOn hp.zone.2 hq.zone.2
  have ht' : p 0 = q 0 := ht (by rwa [tx_sp, hx, tx_sp])
  rw [← tx_sp p, hx, ht', tx_sp]

lemma land_fly (hp : s.Dom i p) : s.land i (s.fly i p) = p := by
  have h : InjOn (s.fly i) {p | s.Dom i p} := fun _ hp _ hq => inj hp hq
  exact h.leftInvOn_invFunOn hp

lemma left (hp : s.Dom i p) : s.land i ∘ s.fly i =ᶠ[𝓝 p] id :=
  hp.ev.mono fun _ h => h.land_fly

variable [Static.API]

lemma land_chart (hp : s.Dom i p) : Chart ∞ (s.land i) (s.fly i p) :=
  hp.chart.inverse hp.left

lemma pull_land (hp : s.Dom i p) :
    model s.ε (s.fly i p) = (L 1 p)⁻¹ ^ 2 • pullback (s.land i) (h 1) (s.fly i p) :=
  hp.chart.pull_scaled_right hp.left hp.pull_model

lemma pull_phys (hp : s.Dom i p) (hy : 0 < Far.y p) :
    model s.ε (s.fly i p) =
      (s.ε * W (s.fly i p)) ^ 2 • pullback (s.land i) (Far.phys (h 1)) (s.fly i p) := by
  rw [pull_scaled (H := h 1) (c := (Far.y p)⁻¹ ^ 2)
    (by rw [hp.land_fly]; rfl), hp.pull_land, smul_smul, ← mul_pow]
  rw [hp.fly_W, w, mul_div_cancel₀ _ s.pos.ne', div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ hy.ne', one_mul]

variable [CurvatureAPI]

lemma valid (hp : s.Dom i p) : ValidAt ∞ (model s.ε) (s.fly i p) := by
  have hx := model_cross s.ε hp.fly_lt
  by_cases hw : 0 < W (s.fly i p)
  · have hy : 0 < Far.y p := (s.w_pos hp.zone).mp (hp.fly_W ▸ hw)
    have hn := (Far.y_pos.mp hy).ne'
    have hf : RicFlat ∞ (Far.phys (h 1)) (s.land i (s.fly i p)) := by
      rw [hp.land_fly]
      exact ⟨hp.zone.metric_phys hn, hp.zone.ricci_phys hn⟩
    refine valid_scaled ⟨hw, hp.fly_lt⟩ s.pos.ne'
      (hf.pull (WithTop.coe_le_coe.mpr le_top) (by simpa using hp.land_chart)) (hp.chart.transfer ?_) hx
    filter_upwards [hp.ev, (Far.contDiffAt_y (k := 0) hp.zone.sp_ne).continuousAt.eventually
      (lt_mem_nhds hy)] with q hq hy
    exact hq.pull_phys hy
  exact ⟨hp.fly_lt, model_metric hp.fly_lt hp.det.2, hx, fun h => (hw h).elim⟩

lemma valid_near (hp : s.Dom i p) : ∀ᶠ q in 𝓝 (s.fly i p), ValidAt ∞ (model s.ε) q :=
  hp.chart.transfer (hp.ev.mono fun _ h => h.valid)

end Dom

lemma past_inward (hp : s.Dom past p) :
    ∃ c > (0 : ℝ), fderiv ℝ (s.fly past) p (tx 1 0) = c • inward (s.fly past p) := by
  let f := fun t => tx t (sp p)
  have hd : HasDerivAt f (tx 1 0) (p 0) := (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have hw := (s.w_cd hp.zone).differentiableAt (by simp)
  have ha := ap_hasDerivAt (s.v past p) hp.lt hp.unit
  refine ⟨_, s.w_vertical hp.zone, (hp.fly_diff.hasFDerivAt.comp_hasDerivAt_of_eq _
    hd (tx_sp p).symm).unique ?_⟩
  refine (ha.scomp_of_eq _ (hw.hasFDerivAt.comp_hasDerivAt_of_eq _ hd (tx_sp p).symm)
    (congrArg s.w (tx_sp p).symm)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => by simp [fly, f, v, ang]

end Shot

/-!
## Lower part of the static face

On the old past, and continuing out along old past Scri.
Also some interaction of the two flight maps along their common
seam.
-/

section
open SmoothBranching.Static Side
variable {p q : V 4} {i : Side}

/-- On the unbent bottom in the DN chart. -/
def AtBase (p : V 4) : Prop := p 0 = F 1 (sp p)

lemma base_iff : AtBase p ↔ p = bottom 1 (sp p) := by
  refine ⟨fun h => ?_, fun h => congrArg (fun x : V 4 => x 0) h⟩
  rw [bottom, ← show p 0 = _ from h, tx_sp]

lemma atZone {p : V 4} (hp : Outer 1 (sp p)) (hb : p 0 ∈ Icc 0 (F 1 (sp p))) :
    Zone 1 p :=
  ⟨hp, by constructor <;> rarith [hp.F_bounds.2, hb.1, hb.2]⟩

namespace Shot
variable (s : Shot)

/-- The line for the lower face, DN coordinates. -/
structure Below (p : V 4) : Prop where
  radius : rad (sp p) = s.J
  time : p 0 ∈ Icc 0 (F 1 (sp p))

def lower : Set (V 4) := {z | z 0 = 0 ∧ W z ∈ Icc 0 s.seam}

variable {s : Shot}

lemma seamDom (hp : s.Dom i p) (hb : AtBase p) (j : Side) : s.Dom j p :=
  ⟨hp.zone, fun _ => Far.y_pos.mpr (hb.symm ▸ hp.zone.outer.F_pos), hp.lt⟩

lemma seamEq (hp : s.Dom i p) (hb : AtBase p) (j : Side) : s.fly i p = s.fly j p := by
  rw [base_iff.mp hb]
  exact s.seam_fly _ _ hp.zone.outer

lemma seamSame (hp : s.Dom i p) {j} (hq : s.Dom j q) (he : s.fly i p = s.fly j q)
    (hb : AtBase p) : p = q :=
  (seamDom hp hb j).inj hq ((seamEq hp hb j).symm.trans he)

lemma Dom.right_ev [Static.API] (hp : s.Dom i p) :
    ∀ᶠ z in 𝓝 (s.fly i p), s.Dom i (s.land i z) ∧ s.fly i (s.land i z) = z := by
  refine hp.chart.transfer (hp.ev.mono fun q hq => ?_)
  rw [hq.land_fly]
  exact ⟨hq, rfl⟩

lemma seamNear [Static.API] (hp : s.Dom past p) (hb : AtBase p) :
    ∀ᶠ z in 𝓝 (s.fly past p),
      (AtBase (s.land past z) ↔ AtBase (s.land future z)) ∧
      (AtBase (s.land future z) → s.land past z = s.land future z) := by
  have he := (seamDom hp hb future).right_ev
  rw [← seamEq hp hb future] at he
  filter_upwards [hp.right_ev, he] with z hi hj
  have hz := hi.2.trans hj.2.symm
  exact ⟨⟨fun h => seamSame hi.1 hj.1 hz h ▸ h,
    fun h => seamSame hj.1 hi.1 hz.symm h ▸ h⟩,
    fun h => (seamSame hj.1 hi.1 hz.symm h).symm⟩

namespace Below

lemma outer (hp : s.Below p) : Outer 1 (sp p) :=
  Ideal.outer.mpr (hp.radius.symm ▸ s.large)

lemma zone (hp : s.Below p) : Zone 1 p := atZone hp.outer hp.time

lemma w_mem (hp : s.Below p) : s.w p ∈ Icc 0 s.seam := by
  refine ⟨(s.w_nonneg hp.zone).mpr (Far.y_nonneg.mpr hp.time.1), ?_⟩
  rw [← s.seam_w hp.radius]
  have h := (s.w_mono hp.outer).monotoneOn hp.zone.2 hp.outer.bottom_zone.2 hp.time.2
  rwa [tx_sp] at h

lemma base (hp : s.Below p) : AtBase p ↔ s.w p = s.seam := by
  have h := (s.w_mono hp.outer).eq_iff_eq hp.zone.2 hp.outer.bottom_zone.2
  rw [tx_sp] at h
  rw [← s.seam_w hp.radius]
  exact h.symm

lemma dom (hp : s.Below p) (hs : s.seam < 2) : s.Dom past p :=
  s.dom_past hp.zone (hp.w_mem.2.trans_lt hs)

lemma fly_mem (hp : s.Below p) (hs : s.seam < 2) : s.fly past p ∈ s.lower :=
  ⟨by rw [fly_time, v, hp.radius, low_J], by rw [(hp.dom hs).fly_W]; exact hp.w_mem⟩

end Below

lemma lower_lt (hs : s.seam < 2) (hp : p ∈ s.lower) : W p < 2 := hp.2.2.trans_lt hs

lemma lower_cover (hs : s.seam < 2) (hp : p ∈ s.lower) :
    ∃ q, s.Below q ∧ s.fly past q = p := by
  let n := s.t.act (N p)
  have hn : rad n = 1 := (s.t.rad_act _).trans (rad_N (lower_lt hs hp))
  let x := s.J • n
  have hx : rad x = s.J := radius s.J_pos hn
  have h : Outer 1 x := outer_rad s.large hn
  have hb {z} (hz : z ∈ Icc 0 (F 1 x)) : s.Below (tx z x) :=
    ⟨by rwa [sp_tx], by rwa [tx_zero, sp_tx]⟩
  have hw0 := (s.w_zero (hb ⟨le_rfl, h.F_pos.le⟩).zone).mpr (Far.y_eq_zero.mpr rfl)
  have hc : ContinuousOn (fun z => s.w (tx z x)) (Icc 0 (F 1 x)) := fun _ hz =>
    ((s.w_cd (hb hz).zone).continuousAt.comp (f := fun z => tx z x)
      (continuous_id.tx continuous_const).continuousAt).continuousWithinAt
  obtain ⟨z, hz, hw⟩ := intermediate_value_Icc h.F_pos.le hc
    ⟨hw0.trans_le hp.2.1, hp.2.2.trans_eq (s.seam_w hx).symm⟩
  have hd := (hb hz).dom hs
  refine ⟨_, hb hz, ap_ext (((hb hz).fly_mem hs).1.trans hp.1.symm)
    (hd.fly_W.trans hw) ?_⟩
  rw [hd.fly_N, Raw.ang, sp_tx, angle s.J_pos hn]
  exact Turn.rev_act ..

/-- Coverage of the late tail of Scri on the same AP branch. -/
lemma tail_cover {ρ} (h : ρ ∈ largeR) (ht : s.low ρ ≤ p 0) (hw : W p = 0) :
    ∃ q, s.Dom past q ∧ ρ ≤ rad (sp q) ∧ q 0 = 0 ∧ s.fly past q = p := by
  obtain ⟨r, hr, hr'⟩ := s.low_surj h ht
  have hR : r ∈ largeR := lt_of_lt_of_le h hr
  have hn : rad (s.t.act (N p)) = 1 := (s.t.rad_act _).trans (rad_N (by rw [hw]; rarith))
  let q := tx 0 (r • s.t.act (N p))
  have hx : rad (sp q) = r := by rw [sp_tx]; exact radius (large_pos hR) hn
  have hz : Zone 1 q :=
    ⟨outer.mpr (by rwa [hx]), by rw [show q 0 = 0 from rfl]; constructor <;> rarith⟩
  have hw' := (s.w_zero hz).mpr (Far.y_eq_zero.mpr rfl)
  have hd := s.dom_past hz (by rw [hw']; rarith)
  refine ⟨_, hd, hr.trans_eq hx.symm, rfl, ap_ext ?_ ?_ ?_⟩
  · rw [fly_time, v, hx, hr']
  · rw [hd.fly_W, hw', hw]
  · rw [hd.fly_N, Raw.ang, sp_tx, angle (large_pos hR) hn, Turn.rev_act]

end Shot

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
