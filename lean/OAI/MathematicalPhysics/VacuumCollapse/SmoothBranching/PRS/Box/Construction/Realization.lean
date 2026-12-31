module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage.StageRiser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.Construction.Orientation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Placing a pair

Proof of `Boxes`: we first construct the coordinates (`exists_dry`), then
install the fields and prove the full specifications (`boxes`).

# Chart construction

SB Ra5 and PRS I.B.5. We construct the coordinates for the paired stationary
placement of `Box`. On each side, if `y` denotes the EF height, we specify

* how `y` increases with chamber radius `r`;
* a time lag `L(y)` (chamber time minus EF time).

We give these directly up to and through the seam, then extend each using the
other side. On the seam collar the lag is affine with slope 500, and `y` is
defined implicitly to get the desired matching of chamber times:

  100 log(8r) = w(y) − w(m) + 1000(y − m),

where `m` is seam height and `w` is the EF time difference between charts.
This is strictly increasing and the large slope ensures the change in EF height
is small without needing to control `w`. All the blends and inversions are
smooth also in families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.Construction

set_option autoImplicit false
noncomputable section
open scoped DecArith RealArith

section

open Set Filter Sphere Mirror
open Real (exp log)
open World (radiusAt radiusAt_zero radiusAt_strictMono)
open scoped Topology ContDiff FastInstances

variable {p : Pair} {i : Bool} {r y : ℝ}

def bridge (p : Pair) (i : Bool) := Ioo (p.c i) (p.Y - p.c (!i))

def window (p : Pair) (i : Bool) := Icc (p.m i - 0.1) (p.m i + 0.1)

theorem mid_reflect (p : Pair) (i : Bool) : p.Y - p.m i = p.m (!i) := by
  cases i <;> simp [Pair.Y]

theorem bridge_reflect (hy : y ∈ bridge p i) : p.Y - y ∈ bridge p (!i) := by
  refine ⟨lt_sub_comm.mp hy.2, ?_⟩
  rw [Bool.not_not]; rarith [hy.1]

theorem window_reflect (hy : y ∈ window p i) : p.Y - y ∈ window p (!i) := by
  constructor <;> darith [hy.1, hy.2, mid_reflect p i]

theorem sub_bridge (hp : p.Valid) : window p i ⊆ bridge p i := by
  intro y hy
  constructor
  · darith [hy.1, hp.m_lower i]
  · darith [hy.2, hp.m_lower (!i), mid_reflect p i]

theorem mid_bridge (hp : p.Valid) (i) : p.m i ∈ bridge p i :=
  sub_bridge hp ⟨by darith, by darith⟩

/-! ## Seam height -/

def phase (p : Pair) (i : Bool) (y : ℝ) :=
  p.w i y - p.w i (p.m i) + 1000 * (y - p.m i)

def seamRadius (p : Pair) (i : Bool) (y : ℝ) := radiusAt (phase p i y)

/-- Height function on the seam collar. -/
def seam (p : Pair) (i : Bool) :=
  Function.invFunOn (seamRadius p i) (bridge p i)

section
variable (hp : p.Valid)
include hp

theorem dw (hy : y ∈ bridge p i) :
    HasDerivAt (p.w i) (1 / (p.rad i).q y) y :=
  (hp.matching _ _ hy.1 hy.2).dw

theorem w_mono (i) : StrictMonoOn (p.w i) (bridge p i) :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ hy => (dw hp hy).continuousAt.continuousWithinAt)
    (by
      intro y h
      have hy := interior_subset h
      rw [(dw hp hy).deriv]
      exact one_div_pos.mpr (hp.q_pos _ _ hy.1 hy.2))

theorem phase_deriv (hy : y ∈ bridge p i) :
    HasDerivAt (phase p i) (1 / (p.rad i).q y + 1000 * 1) y :=
  ((dw hp hy).sub_const _).add (((hasDerivAt_id' y).sub_const _).const_mul 1000)

theorem seam_leftInv (hy : y ∈ bridge p i) : seam p i (seamRadius p i y) = y := by
  have h : StrictMonoOn (seamRadius p i) (bridge p i) := by
    intro a ha b hb hab
    refine radiusAt_strictMono ?_
    unfold phase
    rarith [w_mono hp i ha hb hab, hab]
  exact h.injOn.leftInvOn_invFunOn hy

theorem seam_spec (i) (hr : r ∈ Icc 0.104 0.1425) :
    seam p i r ∈ window p i ∧ phase p i (seam p i r) = clock r := by
  have hp0 : 0 < r := by darith [hr.1]
  obtain ⟨lo, hi⟩ : clock r ∈ Icc (-100) 100 :=
    Stage.Riser.target_bounds ⟨by darith [hr.1], by darith [hr.2]⟩
  have le : p.m i - 0.1 ≤ p.m i + 0.1 := by darith
  have m := mid_bridge hp i
  have ci : ContinuousOn (phase p i) (window p i) :=
    fun _ h => (phase_deriv hp (sub_bridge hp h)).continuousAt.continuousWithinAt
  have mem : clock r ∈ Icc (phase p i (p.m i - 0.1)) (phase p i (p.m i + 0.1)) := by
    constructor
    · unfold phase
      darith [w_mono hp i (sub_bridge hp (left_mem_Icc.mpr le)) m (by darith), lo]
    · unfold phase
      darith [w_mono hp i m (sub_bridge hp (right_mem_Icc.mpr le)) (by darith), hi]
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc le ci mem
  have eq : seam p i r = y := by
    have h := seam_leftInv hp (sub_bridge hp hy)
    rwa [seamRadius, he, radiusAt_clock hp0] at h
  rw [eq]
  exact ⟨hy, he⟩

theorem seam_mid (i) : seam p i 0.125 = p.m i := by
  have e := seam_leftInv hp (mid_bridge hp i)
  rwa [seamRadius, phase, sub_self, sub_self, mul_zero, add_zero, radiusAt_zero,
    show World.rim = 0.125 by norm_num [World.rim]] at e

theorem phase_reflect (hy : y ∈ bridge p i) :
    phase p (!i) (p.Y - y) = -phase p i y := by
  have m := mid_bridge hp i
  unfold phase
  rw [← mid_reflect p i, (hp.matching _ _ hy.1 hy.2).rev, (hp.matching _ _ m.1 m.2).rev]
  rarith

theorem seam_reflect (i) (hr : r ∈ Icc 0.125 0.1425) :
    seam p (!i) (dual r) = p.Y - seam p i r := by
  obtain ⟨hm, he⟩ := seam_spec hp i (r := r) ⟨by darith [hr.1], hr.2⟩
  have hy := sub_bridge hp hm
  have hc := clock_collar (r := r) ⟨by darith [hr.1], hr.2⟩
  rw [dual, swap_center hc.1 hc.2, ← he, ← phase_reflect hp hy]
  exact seam_leftInv hp (bridge_reflect hy)

end

open Sphere.Stage.Riser (blend blend_left blend_right Up Lift lift_blend Dial)

variable {P : ℝ → Pair} {s : ℝ} {k : ℕ}

theorem cd_Y (hs : Pair.SmoothAt P s) : ContDiffAt ℝ ∞ (fun t => (P t).Y) s :=
  (hs.m _).add (hs.m _)

theorem atFst {f : ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f s) (r : ℝ) :
    ContDiffAt ℝ n (fun z => f z.1) (s, r) := hf.comp (s, r) contDiffAt_fst

theorem bridge_mem (hs : Pair.SmoothAt P s) (hy : y ∈ bridge (P s) i) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (s, y), z.2 ∈ bridge (P z.1) i :=
  ((atFst (hs.c i) y).continuousAt.eventually_lt continuousAt_snd hy.1).and
    (continuousAt_snd.eventually_lt (atFst ((cd_Y hs).sub (hs.c (!i))) y).continuousAt hy.2)

theorem lift_seamRadius (hv : (P s).Valid) (hs : Pair.SmoothAt P s) (k : ℕ)
    (hy : y ∈ bridge (P s) i) :
    Lift k (fun t => seamRadius (P t) i) s y := by
  constructor
  · have hm := mid_bridge hv i
    have hc : ContDiffAt ℝ ∞ (fun z => phase (P z.1) i z.2) (s, y) := by
      have m := cdComp (x := (s, y)) contDiffAt_fst (hs.m i)
      exact ((hs.w _ _ hy.1 hy.2).sub
          (cdComp (contDiffAt_fst.prodMk m) (hs.w _ _ hm.1 hm.2))).add
        (contDiffAt_const.mul (contDiffAt_snd.sub m))
    exact contDiffAt_infty.mp (contDiffAt_const.mul ((hc.div_const _).exp)) k
  · have hq := hv.q_pos _ _ hy.1 hy.2
    exact Up.mk (((phase_deriv hv hy).div_const 100).exp.const_mul World.rim)
      (mul_pos World.rim_pos (by positivity))

theorem lift_seam (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s)
    (hk : (k : ℕ∞ω) ≠ 0) (i) (hr : r ∈ Icc 0.104 0.1425) :
    Lift k (fun t => seam (P t) i) s r := by
  obtain ⟨hw, e⟩ := seam_spec (hv s) i hr
  have hy := sub_bridge (hv s) hw
  have e' : seamRadius (P s) i (seam (P s) i r) = r := by
    rw [seamRadius, e, radiusAt_clock (by darith [hr.1])]
  rw [← e']
  exact (lift_seamRadius (hv s) hs k hy).inv hk
    ((bridge_mem hs hy).mono fun z hz => seam_leftInv (hv z.1) hz)

/-! ## Height up to the seam and just beyond -/

def start : ℝ := Box.speed / 2.69
def finish : ℝ := Box.speed / 2.68

def center (r : ℝ) := -1 - Box.speed / r

def mark (p : Pair) (i : Bool) (r : ℝ) := p.c i + (r - 0.1)

def inner (p : Pair) (i : Bool) (r : ℝ) :=
  blend start finish r (center r) (mark p i r)

def lower (p : Pair) (i : Bool) (r : ℝ) :=
  blend 0.105 0.108 r (inner p i r) (seam p i r)

theorem start_lt : start < finish :=
  div_lt_div_of_pos_left Box.speed_pos (by norm_num) (by norm_num)

theorem tiny : finish < 0.08 := by
  rw [finish, Box.speed, div_lt_iff₀ (by norm_num), Real.exp_neg, ← one_div,
    div_lt_iff₀ (Real.exp_pos _)]
  darith [Real.add_one_le_exp 100]

theorem inner_mark (hr : 0.08 ≤ r) : inner p i r = mark p i r :=
  blend_right start_lt (tiny.le.trans hr)

theorem lower_seam (hr : 0.108 ≤ r) : lower p i r = seam p i r :=
  blend_right (by norm_num) hr

theorem lower_inner (hr : r ≤ 0.105) : lower p i r = inner p i r :=
  blend_left (by norm_num) hr

theorem lift_inner (hv : (P s).Valid) (hs : Pair.SmoothAt P s)
    (k : ℕ) (i) (hr : 0 < r) :
    Lift k (fun t => inner (P t) i) s r := by
  refine lift_blend start_lt (f := fun _ => center) (g := fun t => mark (P t) i)
    (fun _ => ⟨?_, ?_⟩) (fun _ => ⟨?_, ?_⟩) ?_
  · exact contDiffAt_const.sub (contDiffAt_const.div contDiffAt_snd hr.ne')
  · refine Up.mk ((hasDerivAt_const r (-1 : ℝ)).sub
      ((hasDerivAt_const r Box.speed).div (hasDerivAt_id' r) hr.ne')) ?_
    simp only [zero_mul, mul_one, zero_sub, neg_div, neg_neg]
    exact div_pos Box.speed_pos (by positivity)
  · exact (atFst (contDiffAt_infty.mp (hs.c i) k) r).add
      (contDiffAt_snd.sub contDiffAt_const)
  · exact Up.mk (((hasDerivAt_id' r).sub_const _).const_add _) one_pos
  · intro _ hf
    have he : 2.68 ≤ Box.speed / r := by
      rw [le_div_iff₀ hr, mul_comm, ← le_div_iff₀ (by norm_num)]
      exact hf
    unfold center mark
    darith [he, hv.c_lower i, hr]

theorem lift_lower (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s)
    (hk : (k : ℕ∞ω) ≠ 0) (i) (hr : 0 < r) (hr' : r ≤ 0.1425) :
    Lift k (fun t => lower (P t) i) s r := by
  refine lift_blend (by norm_num)
    (fun _ => lift_inner (hv s) hs k i hr)
    (fun h => lift_seam hv hs hk i ⟨by darith [h], hr'⟩) ?_
  intro hl hu
  rw [inner_mark (by darith [hl]), mark]
  have hw := (seam_spec (hv s) i (r := r) ⟨by darith [hl], hr'⟩).1
  darith [hw.1, (hv s).m_lower i, hu]

/-! ## Global height -/

def high (p : Pair) (i : Bool) (r : ℝ) :=
  if r < 0.125 then lower p i r else p.Y - lower p (!i) (dual r)

theorem dual_le (hr : 0.125 ≤ r) : dual r ≤ 0.125 := by
  rw [← dual_rim]
  exact dual_anti.antitoneOn (show (0 : ℝ) < 0.125 by norm_num)
    (show 0 < r by darith [hr]) hr

section
variable (hp : p.Valid)
include hp

theorem high_lower (i) (hr : r ≤ 0.1425) : high p i r = lower p i r := by
  rcases lt_or_ge r 0.125 with hlo | hlo
  · exact ite_eq_left hlo
  have hd : 0.108 ≤ dual r := by
    rw [dual_collar ⟨by darith [hlo], hr⟩, le_div_iff₀ (by darith [hlo])]
    darith [hr]
  rw [high, ite_eq_right hlo.not_gt, lower_seam hd, lower_seam (by darith [hlo]),
    seam_reflect hp i ⟨hlo, hr⟩, sub_sub_cancel]

theorem high_mark (i) (hr : r ∈ Icc 0.08 0.103) :
    high p i r = p.c i + (r - 0.1) := by
  rw [high_lower hp _ (by darith [hr.2]), lower_inner (by darith [hr.2]),
    inner_mark hr.1, mark]

theorem high_mid (i) : high p i 0.125 = p.m i := by
  rw [high_lower hp _ (by norm_num), lower_seam (by norm_num), seam_mid hp]

theorem high_collar (i) (hr : r ∈ Icc 0.125 0.1425) :
    high p i r ∈ window p i ∧ phase p i (high p i r) = clock r := by
  rw [high_lower hp _ hr.2, lower_seam (by darith [hr.1])]
  exact seam_spec hp i ⟨by darith [hr.1], hr.2⟩

theorem high_center (i) (hr : r ≤ start) : high p i r = center r := by
  have h := (hr.trans_lt start_lt).trans tiny
  rw [high_lower hp _ (by darith [h]), lower_inner (by darith [h])]
  exact blend_left start_lt hr

theorem high_reflect_right (i) (hr : 0.125 ≤ r) :
    high p (!i) (dual r) = p.Y - high p i r := by
  conv_rhs => rw [high, ite_eq_right hr.not_gt, sub_sub_cancel]
  exact high_lower hp _ (by darith [dual_le hr])

theorem high_reflect (i) (hr : 0 < r) : high p (!i) (dual r) = p.Y - high p i r := by
  rcases le_total 0.125 r with h | h
  · exact high_reflect_right hp i h
  have hd : 0.125 ≤ dual r := by
    rw [← dual_rim]
    exact dual_anti.antitoneOn hr (hr.trans_le h) h
  have e := high_reflect_right hp (!i) hd
  rw [Bool.not_not, dual_dual hr] at e
  rw [e, sub_sub_cancel]

end

theorem lift_congr {f g : ℝ → ℝ → ℝ} (hf : Lift k f s r)
    (he : (fun z => g z.1 z.2) =ᶠ[𝓝 (s, r)] (fun z => f z.1 z.2)) : Lift k g s r := by
  refine ⟨hf.cd.congr_of_eventuallyEq he, ?_⟩
  have e : g s =ᶠ[𝓝 r] f s :=
    he.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
  exact hf.up.congr e

theorem lift_high (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s)
    (hk : (k : ℕ∞ω) ≠ 0) (i) (hr : 0 < r) :
    Lift k (fun t => high (P t) i) s r := by
  rcases le_or_gt r 0.125 with h | h
  · have h' : r < 0.1425 := by darith [h]
    exact lift_congr (lift_lower hv hs hk i hr h'.le)
      ((continuousAt_snd.eventually (gt_mem_nhds h')).mono fun z hz =>
        high_lower (hv z.1) i hz.le)
  have lo := lift_lower hv hs hk (!i) (dual_pos r) (by darith [dual_le h.le])
  refine lift_congr (f := fun t x => (P t).Y - lower (P t) (!i) (dual x)) ⟨?_, ?_⟩ ?_
  · exact (atFst (contDiffAt_infty.mp (cd_Y hs) k) r).sub
      (lo.cd.comp (f := fun z => (z.1, dual z.2)) (s, r)
        (contDiffAt_fst.prodMk ((contDiffAt_infty.mp (cd_dual hr) k).comp (s, r) contDiffAt_snd)))
  · exact Up.mk ((lo.up.diff.hasDerivAt.comp r
      ((cd_dual hr).differentiableAt (by simp)).hasDerivAt).const_sub _)
      (neg_pos.mpr (mul_neg_of_pos_of_neg lo.up.pos (dual_deriv_neg hr)))
  · exact (continuousAt_snd.eventually (lt_mem_nhds h)).mono fun z hz => ite_eq_right hz.asymm

theorem cd_of_lift {f : ℝ → ℝ → ℝ} (hf : ∀ {k : ℕ}, (k : ℕ∞ω) ≠ 0 → Lift k f s r) :
    ContDiffAt ℝ ∞ (fun z => f z.1 z.2) (s, r) :=
  contDiffAt_infty.mpr fun k =>
    (hf (k := k+1) (by simp)).cd.of_le (by exact_mod_cast k.le_succ)

section
variable (hp : p.Valid)
include hp

theorem up_high (i) (hr : 0 < r) : Up (high p i) r :=
  (lift_high (k := 1) (fun _ => hp) hp.smooth (by simp) i hr).up

theorem high_mono (i) : StrictMonoOn (high p i) (Ioi 0) :=
  Stage.Riser.strictMono_up (convex_Ioi _) (fun _ => up_high hp i)

/-! ## Inversion -/

theorem center_hit (i) (hy : y ≤ -3.7) :
    0 < Box.speed / (-1 - y) ∧ high p i (Box.speed / (-1 - y)) = y := by
  have hp' := Box.speed_pos
  have h : 0 < -1 - y := by darith [hy]
  have h' : Box.speed / (-1 - y) ≤ start :=
    div_le_div_of_nonneg_left hp'.le (by norm_num) (by darith [hy])
  refine ⟨div_pos hp' h, ?_⟩
  rw [high_center hp i h', center, div_div_cancel₀ hp'.ne', sub_sub_cancel]

theorem high_below (i) (y : ℝ) : ∃ r > 0, high p i r ≤ y :=
  let h := center_hit hp i (min_le_left (-3.7) y)
  ⟨_, h.1, h.2.trans_le (min_le_right ..)⟩

def radAt (p : Pair) (i : Bool) :=
  Function.invFunOn (high p i) (Ioi 0)

theorem rad_high (i) (hr : 0 < r) : radAt p i (high p i r) = r :=
  (high_mono hp i).injOn.leftInvOn_invFunOn hr

theorem rad_spec (i) (y) : 0 < radAt p i y ∧ high p i (radAt p i y) = y := by
  obtain ⟨a, ha, l⟩ := high_below hp i y
  obtain ⟨b, hb, u⟩ := high_below hp (!i) (p.Y - y)
  have ge : y ≤ high p i (dual b) := by
    have h := high_reflect hp (!i) hb
    rw [Bool.not_not] at h
    rarith [h, u]
  have hc : ContinuousOn (high p i) (Ioi 0) :=
    fun _ hr => (up_high hp i hr).diff.continuousAt.continuousWithinAt
  obtain ⟨r, hr, e⟩ := isPreconnected_Ioi.intermediate_value ha (dual_pos b) hc ⟨l, ge⟩
  rw [← e, rad_high hp i hr]
  exact ⟨hr, rfl⟩

theorem rad_core (i) (hy : y ≤ -3.7) : radAt p i y = Box.speed / (-1 - y) := by
  obtain ⟨hr, e⟩ := center_hit hp i hy
  have h := rad_high hp i hr
  rwa [e] at h

theorem rad_mid (i) : radAt p i (p.m i) = 0.125 := by
  rw [← high_mid hp i, rad_high hp i (by norm_num)]

theorem rad_mono (i) : StrictMono (radAt p i) := by
  intro a b h
  have ha := rad_spec hp i a
  have hb := rad_spec hp i b
  rwa [← (high_mono hp i).lt_iff_lt ha.1 hb.1, ha.2, hb.2]

theorem rad_reflect (i y) : radAt p (!i) (p.Y - y) = dual (radAt p i y) := by
  have h := rad_spec hp i y
  have e := high_reflect hp i h.1
  rw [h.2] at e
  rw [← e, rad_high hp _ (dual_pos _)]

theorem zoom_reflect (i y) :
    clock (radAt p (!i) (p.Y - y)) = swap (clock (radAt p i y)) := by
  rw [rad_reflect hp, dual, clock_radiusAt]

theorem room (i) : high p i 0.142 < p.Y - p.c (!i) :=
  (sub_bridge hp (high_collar hp i (r := 0.142) ⟨by norm_num, by norm_num⟩).1).2

theorem zone_lt (hr : radAt p i y ≤ 0.142) : y < p.Y - p.c (!i) := by
  have h : y ≤ high p i 0.142 := by
    rwa [← (rad_mono hp i).le_iff_le, rad_high hp i (by norm_num)]
  exact h.trans_lt (room hp i)

end

theorem cd_rad (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s) (i y) :
    ContDiffAt ℝ ∞ (fun z => radAt (P z.1) i z.2) (s, y) := by
  obtain ⟨hr, e⟩ := rad_spec (hv s) i y
  rw [← e]
  exact cd_of_lift (f := fun t => radAt (P t) i) (fun hk => (lift_high hv hs hk i hr).inv hk
    ((continuousAt_snd.eventually (lt_mem_nhds hr)).mono fun z hz =>
      rad_high (hv z.1) i hz))

/-! ## Lag. First extend the core formula with small fixed slope;
then add an extra rise to impose the large seam slope. -/

def shortDial : Dial := ⟨-3.69, -3.68, by norm_num, by norm_num, by norm_num⟩

def basic (y : ℝ) := shortDial.clock y - log shortDial.price

theorem basic_cd : ContDiff ℝ ∞ basic := shortDial.clock_cd.sub contDiff_const

theorem basic_core (hy : y ≤ -3.7) : exp (basic y) * (1 + 1 / y) = 1 := by
  rw [basic, Real.exp_sub, Real.exp_log shortDial.price_pos, div_mul_eq_mul_div,
    shortDial.clock_core (hy.trans (show _ ≤ -3.69 by norm_num)), div_self shortDial.price_pos.ne']

theorem basic_affine {x} (hx : -3.68 ≤ x) (hy : -3.68 ≤ y) :
    basic y = basic x + 0.01 * (y - x) := by
  rw [basic, basic, shortDial.clock_plain hx, shortDial.clock_plain hy]
  darith

theorem basic_rate (hp : p.Valid) (hy : y < p.Y - p.c (!i)) :
    0 < deriv basic y ∧ 0 < 1 + (p.rad i).q y * deriv basic y := by
  have e : deriv basic y = shortDial.rate y := ((shortDial.clock_deriv y).sub_const _).deriv
  rw [e]
  refine ⟨shortDial.rate_pos, shortDial.rate_good ?_ ?_⟩
  · exact fun h => (hp.core i y (h.trans (by change -3.68 ≤ _; norm_num))).q
  · exact fun h => (hp.q_bound i y ((show (-6 : ℝ) ≤ -3.68 by norm_num).trans h) hy).1.le

def rise (v : ℝ) := Real.smoothTransition (10 * (v + 0.3)) * (499.99 * (v + 0.3))

theorem rise_cd : ContDiff ℝ ∞ rise := by
  unfold rise
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem rise_zero {v} (hv : v ≤ -0.3) : rise v = 0 := by
  rw [rise, Real.smoothTransition.zero_of_nonpos (by darith [hv]), zero_mul]

theorem rise_late {v} (hv : -0.2 ≤ v) : rise v = 499.99 * (v + 0.3) := by
  rw [rise, Real.smoothTransition.one_of_one_le (by darith [hv]), one_mul]

theorem rise_mono : Monotone rise := by
  intro v u h
  rcases le_total u (-0.3) with hu | hu
  · rw [rise_zero hu, rise_zero (h.trans hu)]
  · exact mul_le_mul_of_nonneg
      (Real.smoothTransition.monotone (by darith [h])) (by darith [h])
      (Real.smoothTransition.nonneg _) (by darith [hu])

def stamp (p : Pair) (i : Bool) := log ((p.rad i).R (p.m i))

def offset (p : Pair) (i : Bool) := stamp p i - basic (p.m i) - rise 0

def early (p : Pair) (i : Bool) (y : ℝ) :=
  offset p i + basic y + rise (y - p.m i)

section
variable (hp : p.Valid)
include hp

theorem R_mid (i) : 0 < (p.rad i).R (p.m i) :=
  (hp.frozen i _ (mid_bridge hp i).2).R_pos

theorem stamp_reflect (i) : stamp p (!i) = p.w i (p.m i) + stamp p i := by
  have h := mid_bridge hp i
  rw [stamp, stamp, ← mid_reflect p i, (hp.matching _ _ h.1 h.2).R,
    Real.log_mul (Real.exp_pos _).ne' (R_mid hp i).ne', Real.log_exp]

theorem m_gt (i) : -3 < p.m i := by darith [hp.m_lower i, hp.c_lower i]

theorem early_seam (hy : y ∈ window p i) :
    early p i y = stamp p i + 500 * (y - p.m i) := by
  have h := m_gt hp i
  rw [early, offset, rise_late (by norm_num), rise_late (by darith [hy.1])]
  darith [basic_affine (show -3.68 ≤ p.m i by darith [h])
    (show -3.68 ≤ y by darith [hy.1, h])]

theorem early_rate (hy : y < p.Y - p.c (!i)) :
    0 < deriv (early p i) y ∧ 0 < 1 + (p.rad i).q y * deriv (early p i) y := by
  let f := fun x => rise (x - p.m i)
  have fd : DifferentiableAt ℝ f y :=
    (rise_cd.differentiable (by simp)).differentiableAt.comp y
      (differentiableAt_id.sub_const _)
  have he : deriv (early p i) y = deriv basic y + deriv f y :=
    ((((basic_cd.differentiable (by simp) y).hasDerivAt).const_add _).add fd.hasDerivAt).deriv
  have fm : Monotone f := fun _ _ h => rise_mono (by rarith [h])
  obtain ⟨d, g⟩ := basic_rate hp hy
  have hd : 0 < deriv (early p i) y := by
    rw [he]; exact add_pos_of_pos_of_nonneg d fm.deriv_nonneg
  refine ⟨hd, ?_⟩
  rcases lt_or_ge (p.c i) y with h | h
  · exact add_pos one_pos (mul_pos (hp.q_pos _ _ h hy) hd)
  have e : f =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
    (gt_mem_nhds (show y < p.m i - 0.3 by darith [h, hp.m_lower i])).mono fun z hz =>
      rise_zero (by darith [hz])
  rwa [he, e.deriv_eq, deriv_const, add_zero]

end

theorem offset_cd (hv : (P s).Valid) (hs : Pair.SmoothAt P s) (i) :
    ContDiffAt ℝ ∞ (fun t => offset (P t) i) s := by
  have m := mid_bridge hv i
  have R : ContDiffAt ℝ ∞ (fun z => ((P z.1).rad i).R z.2) (s, (P s).m i) :=
    contDiffAt_infty.mpr fun n =>
      ((hs.low n i _ m.2).regular (hv.q_pos _ _ m.1 m.2).ne').R
  exact (((cdComp (contDiffAt_id.prodMk (hs.m i)) R).log (R_mid hv i).ne').sub
    (cdComp (hs.m i) basic_cd.contDiffAt)).sub contDiffAt_const

theorem early_cd (hv : (P s).Valid) (hs : Pair.SmoothAt P s) (i y) :
    ContDiffAt ℝ ∞ (fun z => early (P z.1) i z.2) (s, y) :=
  ((atFst (offset_cd hv hs i) y).add
      (cdComp contDiffAt_snd basic_cd.contDiffAt)).add
    (cdComp (contDiffAt_snd.sub (atFst (hs.m i) y)) rise_cd.contDiffAt)

/-- Lag. Beyond the seam it is defined by matching to the early lag
on the other side. -/
def delay (p : Pair) (i : Bool) (y : ℝ) :=
  if y < p.m i then early p i y
  else early p (!i) (p.Y - y) - p.w i y + clock (radAt p i y)

section
variable (hp : p.Valid)
include hp

theorem delay_early (hu : radAt p i y ≤ 0.1425) : delay p i y = early p i y := by
  rcases lt_or_ge y (p.m i) with h | h
  · exact ite_eq_left h
  have hl := (rad_mono hp i).monotone h
  rw [rad_mid hp] at hl
  have hc := high_collar hp i ⟨hl, hu⟩
  rw [(rad_spec hp i y).2] at hc
  rw [delay, ite_eq_right h.not_gt, early_seam hp hc.1,
    early_seam hp (window_reflect hc.1), stamp_reflect hp, ← hc.2, phase]
  rarith [mid_reflect p i]

theorem delay_left (hy : y ≤ p.m i) : delay p i y = early p i y :=
  delay_early hp (((rad_mono hp i).monotone hy).trans (by rw [rad_mid hp]; norm_num))

theorem delay_mid (i) : delay p i (p.m i) = stamp p i := by
  rw [delay_left hp le_rfl, early, offset, sub_self]
  rarith

theorem delay_core (i) (hy : y ≤ -3.7) :
    exp (delay p i y) * (1 + 1 / y) = exp (offset p i) := by
  have hm := m_gt hp i
  rw [delay_left hp (by darith [hy, hm]), early, rise_zero (by darith [hy, hm]), add_zero,
    Real.exp_add, mul_assoc, basic_core hy, mul_one]

theorem delay_plain (hy : y ≤ p.c i + 0.03) :
    delay p i y = offset p i + basic y := by
  have hm := hp.m_lower i
  rw [delay_left hp (by darith [hy, hm]), early, rise_zero (by darith [hy, hm]), add_zero]

theorem delay_mark (i) {v} (hv : |v| ≤ 0.03) :
    delay p i (p.c i + v) = delay p i (p.c i) + 0.01 * v := by
  rw [abs_le] at hv
  have hc := hp.c_lower i
  rw [delay_plain hp (by darith [hv]), delay_plain hp (by darith),
    basic_affine (x := p.c i) (by darith [hc]) (by darith [hc, hv]),
    add_sub_cancel_left, ← add_assoc]

theorem delay_match_right (hy : p.m i ≤ y) :
    p.w i y + delay p i y - delay p (!i) (p.Y - y) = shift (clock (radAt p i y)) := by
  have he : p.Y - y ≤ p.m (!i) := by rarith [mid_reflect p i, hy]
  have h := (rad_mono hp i).monotone hy
  rw [rad_mid hp] at h
  rw [delay_left hp he, delay, ite_eq_right hy.not_gt, shift_right
    (clock_collar_low (by darith [h]))]
  rarith

theorem delay_match (hy : y ∈ bridge p i) :
    p.w i y + delay p i y - delay p (!i) (p.Y - y) = shift (clock (radAt p i y)) := by
  rcases le_total (p.m i) y with h | h
  · exact delay_match_right hp h
  have he : p.m (!i) ≤ p.Y - y := by rarith [mid_reflect p i, h]
  have e := delay_match_right hp he
  rw [zoom_reflect hp, shift_swap, sub_sub_cancel, Bool.not_not,
    (hp.matching _ _ hy.1 hy.2).rev] at e
  rarith [e]

end

theorem early_local (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s)
    (hr : radAt (P s) i y ≤ 0.142) :
    (fun z => delay (P z.1) i z.2) =ᶠ[𝓝 (s, y)] (fun z => early (P z.1) i z.2) := by
  have h : radAt (P s) i y < 0.1425 := by darith [hr]
  filter_upwards [(cd_rad hv hs i y).continuousAt.eventually (gt_mem_nhds h)] with z hz
  exact delay_early (hv z.1) hz.le

theorem delay_rate (hp : p.Valid) (hr : radAt p i y ≤ 0.142) :
    0 < deriv (delay p i) y ∧ 0 < 1 + (p.rad i).q y * deriv (delay p i) y := by
  have e : delay p i =ᶠ[𝓝 y] early p i :=
    (early_local (fun _ => hp) hp.smooth hr).comp_tendsto
      (continuousAt_const.prodMk_nhds continuousAt_id)
  rw [e.deriv_eq]
  exact early_rate hp (zone_lt hp hr)

theorem delay_cd (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s)
    (hy : y < (P s).Y - (P s).c (!i)) :
    ContDiffAt ℝ ∞ (fun z => delay (P z.1) i z.2) (s, y) := by
  rcases le_or_gt y ((P s).m i) with h | h
  · have hr := (rad_mono (hv s) i).monotone h
    rw [rad_mid (hv s)] at hr
    exact (early_cd (hv s) hs i y).congr_of_eventuallyEq
      (early_local hv hs (by darith [hr]))
  have hw := hs.w i y ((mid_bridge (hv s) i).1.trans h) hy
  have he : ContDiffAt ℝ ∞ (fun z => early (P z.1) (!i) ((P z.1).Y - z.2)) (s, y) :=
    cdComp (contDiffAt_fst.prodMk ((atFst (cd_Y hs) y).sub contDiffAt_snd))
      (early_cd (hv s) hs (!i) _)
  have hc : ContDiffAt ℝ ∞ (fun z => clock (radAt (P z.1) i z.2)) (s, y) :=
    contDiffAt_const.mul ((contDiffAt_const.mul (cd_rad hv hs i y)).log
      (mul_ne_zero (by norm_num) (rad_spec (hv s) i y).1.ne'))
  exact ((he.sub hw).add hc).congr_of_eventuallyEq
    (((atFst (hs.m i) y).continuousAt.eventually_lt continuousAt_snd h).mono
      fun z hz => ite_eq_right hz.asymm)

/-! ## Assembly -/

def stage (p : Pair) : Box where
  p := p
  portal i := ⟨1, high p i, radAt p i, delay p i⟩
  C i := exp (offset p i)
  g := 0
  root := 0

theorem soft (hv : ∀ t, (P t).Valid) (hs : Pair.SmoothAt P s) :
    Box.SoftAt (stage ∘ P) s where
  pair := hs
  C i := (offset_cd (hv s) hs i).exp
  height i _ hr := cd_of_lift fun hk => lift_high hv hs hk i hr
  radius := cd_rad hv hs
  lag _ _ := delay_cd hv hs
  σ _ := contDiffAt_const

theorem freeze {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ (fun z => f z.2) ((0 : ℝ), y)) :
    ContDiffAt ℝ ∞ f y :=
  hf.comp y (contDiffAt_const.prodMk contDiffAt_id)

theorem dry (hp : p.Valid) : (stage p).Dry := by
  have hs : Box.SoftAt (fun _ => stage p) 0 := soft (fun _ => hp) hp.smooth
  exact {
    pair := hp
    sound := fun i => {
      sign := one_mul _
      pos := fun y => (rad_spec hp i y).1
      height_radius := fun y => (rad_spec hp i y).2
      radius_height := rad_high hp i }
    σ := fun _ => rfl
    height_cd := fun i _ hr => freeze (hs.height i hr)
    radius_cd := fun i y => freeze (hs.radius i y)
    lag_cd := fun i _ hy => freeze (hs.lag i hy)
    height_deriv := fun i _ => up_high hp i
    C_pos := fun _ => Real.exp_pos _
    radius_core := fun i _ => rad_core hp i
    lag_core := fun i _ => delay_core hp i
    height_mark := fun i _ => high_mark hp i
    lag_mark := delay_mark hp
    height_mid := high_mid hp
    lag_mid := delay_mid hp
    zoom_match := zoom_reflect hp
    lag_match := fun _ _ l r => delay_match hp ⟨l, r⟩
    room := room hp
    lag_deriv := fun _ _ => delay_rate hp }

/-- Dry coordinates (without the fields), smooth in families. -/
theorem exists_dry : ∃ F : Pair → Box,
    (∀ p, (F p).p = p) ∧
    (∀ {p}, p.Valid → (F p).Dry) ∧
    (∀ {P : ℝ → Pair} {s}, (∀ t, (P t).Valid) → Pair.SmoothAt P s →
      Box.SoftAt (F ∘ P) s) :=
  ⟨stage, fun _ => rfl, dry, soft⟩

end

/-!
# Installing the fields

Using only the dry properties. We choose `Lamp` data pointwise:

* axis or origin: explicit;
* otherwise use a chart of chamber radius ≤ 0.125. The frame equation
  (metric only) ensures a good view first in chamber coordinates, then
  also in Cartesian coordinates (`cart`). So we have the right orientation;
  the gas brightness can be installed. Show realization at all chart
  presentations using matching on the bridge.

This gives the full visual specification (`Scene`) and lets us invoke
radial-to-spacetime transfer also for the field equations (`Music`).
Regularity uses local formulas through these same charts, or the explicit
core metric on an axis neighborhood.
-/

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Sphere Cyl Render
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Elementwise
sb_fix_matrix

/-! ## Chamber and Cartesian criteria at dry presentations -/

variable {S : Box} {x u : V 4} {i : Bool} {t : ℝ × ℝ} {h : SO}

def AtFrame (S : Box) (g : Fabric) (i : Bool) (t : ℝ × ℝ) (h : SO) :=
  FrameEq (met g ((S.panel i).atFrame t h)) ((S.panel i).frame t h)
    (S.q i t.2) (S.a i t)

def Here (S : Box) (i : Bool) (t : ℝ × ℝ) (h : SO) :=
  (S.portal i).panel.atFrame t h

section
variable {g : Fabric} (d : S.Dry)
include d

theorem chamber (hr : S.radius i t.2 ≤ 0.142) (f : AtFrame S g i t h) :
    View (gi (face i g) (Here S i t h)) ((S.portal i).panel.frame t h)
      (S.q i t.2) (S.b i t.2) 1 := by
  have wa : S.a i t = exp (-2 * Here S i t h 0) * S.b i t.2 := by
    rw [a, b, Here, d.portal_time, neg_mul, ← mul_neg, two_mul, Real.exp_add,
      ← sq, ← mul_pow, ← mul_div_assoc, ← Real.exp_add, neg_add,
      neg_add_cancel_right]
  have hy := d.zone hr
  obtain ⟨l, j⟩ := d.lag_deriv i hr
  rw [← d.σ i]
  exact ((d.good hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).view
    (frame_chamber f (d.frame hy _) wa) l j

theorem radial (hr : S.radius i t.2 ∈ Icc 0.104 0.142) (f : AtFrame S g i t h) :
    (Cone.ofSlice (gi (face i g) (Here S i t h))).temporal (tx 0 (sp (Here S i t h))) := by
  have hc := chamber d hr.2 f
  rw [← d.σ i] at hc
  have hy := d.zone hr.2
  rw [Here, Portal.sp_atFrame]
  exact ((d.good hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).radial_temporal hc
    (d.q_pos (d.bridge (by darith [hr.1])) hy)
    (by rw [d.σ, one_mul]; exact mul_pos (d.radius_deriv _ _) (d.radius_pos _ _))

theorem cart (hr : S.radius i t.2 ≤ 0.125) (f : AtFrame S g i t h) :
    View (met g ((S.panel i).atFrame t h)) ((S.panel i).frame t h)
      (S.q i t.2) (S.a i t) (sign i) := by
  have hr' : S.radius i t.2 ≤ 0.142 := by darith [hr]
  have hb := chamber d hr' f
  refine view_cart (u := (S.portal i).panel.atFrame t h)
    f (d.frame (d.zone hr') h) hb
    (light_i (by rw [d.portal_rad]; exact hr.trans (by norm_num [World.rim]))
      hb.sliced (fun hu => radial d ?_ f))
  rw [d.portal_rad] at hu
  exact ⟨by darith [hu], hr'⟩

theorem chamberHit (hu : sp u ≠ 0) (i : Bool) :
    ∃ t h, (S.portal i).panel.atFrame t h = u :=
  ⟨_, (d.sound i).exists_atFrame hu⟩

theorem dominant (hx : sp x ≠ 0) :
    ∃ i t h, S.radius i t.2 ≤ 0.125 ∧ t.2 < S.top i ∧ (S.panel i).atFrame t h = x := by
  have hn : x ≠ 0 := by rintro rfl; exact hx sp_zero
  obtain ⟨i, _, hr⟩ := own_exists hn
  obtain ⟨t, h, rfl⟩ : ∃ t h, (S.panel i).atFrame t h = x := ⟨_, d.exists_atFrame i hx⟩
  rw [S.atFrame, outof_into, d.portal_rad] at hr
  exact ⟨i, t, h, hr, d.zone (by darith [hr]), rfl⟩

theorem do_base (f : ∀ {i t}, t.2 < S.top i → ∀ h, AtFrame S g i t h)
    (axis : ∀ x, x ≠ 0 → sp x = 0 → Sliced (met g x)) :
    ∀ i, Base (face i g) := by
  apply base_of_chambers_given light_i
  · intro i u hu
    by_cases he : sp u = 0
    · exact sliced_axis (axis _ (into_ne i u) (sp_into_zero.mpr he)) he
    obtain ⟨t, h, rfl⟩ := chamberHit d he i
    rw [d.portal_rad] at hu
    have hr : S.radius i t.2 ≤ 0.142 := by darith [hu]
    exact (chamber d hr (f (d.zone hr) h)).sliced
  · intro i u hu
    obtain ⟨t, h, rfl⟩ := chamberHit d
      (u := u) (rad_pos_iff.mp (by darith [hu.1])) i
    rw [d.portal_rad] at hu
    have hr : S.radius i t.2 ≤ 0.142 := by darith [hu.2]
    exact radial d ⟨hu.1, hr⟩ (f (d.zone hr) h)

end

theorem sides (i j : Bool) : j = i ∨ j = (!i) := by cases i <;> cases j <;> decide

theorem port_unique {j} (hx : sp x = 0) (hi : x ∈ port i) (hj : x ∈ port j) : j = i := by
  rcases sides i j with h | h
  · exact h
  rw [h, ← into_outof hi] at hj
  rw [← into_outof hi] at hx
  exact False.elim ((into_mem_other.mp hj) (sp_into_zero.mp hx))

def flat (S : Box) (i : Bool) := pull (eta 4) (S.D i)

theorem flat_sliced (d : S.Dry) (i) : Sliced (flat S i) :=
  (sliced_eta 4).pull_of_zero (d.D_det i)
    (fun v hv => by rw [S.D_mulVec, Pi.smul_apply, tx_zero, hv, mul_zero, smul_zero])

theorem flat_spin (S : Box) (i k) : pull (flat S i) (SO.spin k) = flat S i := by
  have e : pull (eta 4) (SO.spin k) = eta 4 := by
    rw [pull, SO.spin, eta_block, transpose_spaceBlock, ← spaceBlock_mul,
      ← spaceBlock_mul, one_mul, mul_one, Matrix.mul_one, SO.transpose_mul]
  rw [flat, ← pull_mul, S.D_spin, pull_mul, e]

/-! ## Local choice of chart and angular frame in families -/

variable {F : ℝ → Box} {s : ℝ}

theorem patch (d : ∀ s, (F s).Dry) (hf : SoftAt F s) (hx : sp x ≠ 0) :
    ∃ (i : Bool) (T : ℝ × V 4 → ℝ × ℝ) (H : ℝ × V 4 → SO),
      ContDiffAt ℝ ∞ T (s, x) ∧
      ContDiffAt ℝ ∞ (fun z => ((F z.1).panel i).frame (T z) (H z)) (s, x) ∧
      ∀ᶠ z : ℝ × V 4 in 𝓝 (s, x), (T z).2 < (F z.1).top i ∧
        ((F z.1).panel i).atFrame (T z) (H z) = z.2 := by
  obtain ⟨i, t, h, -, hy, he⟩ := dominant (d s) hx
  let θ := fun z : ℝ × V 4 => dir (sp z.2)
  have hd : 1 + SO.ang h ⬝ᵥ θ (s, x) ≠ 0 := by
    unfold θ
    rw [← he, (d s).dir_atFrame, SO.dot_ang]; norm_num
  have hy' : ((F s).loc i x).2 < (F s).top i := by
    rwa [← he, (d s).loc_atFrame]
  have ht := hf.loc hx hy'
  have hx' : ContDiffAt ℝ ∞ (fun z => sp z.2) (s, x) :=
    cdComp contDiffAt_snd contDiff_sp.contDiffAt
  have hc : ContDiffAt ℝ ∞ θ (s, x) := cdComp hx' (contDiffAt_dir hx)
  let H z := h * SO.r (SO.proj h (θ z))
  have hH : ContDiffAt ℝ ∞ (fun z => (H z).1) (s, x) :=
    contDiffAt_const.matrix_mul (SO.contDiff_r.comp_contDiffAt (s, x)
      (cdComp hc (SO.contDiffAt_proj h hd)))
  refine ⟨i, _, H, ht, Panel.SmoothAt.frame (H := fun r => (F r).panel i)
    (a := Prod.fst) ?_ contDiffAt_fst ht hH, ?_⟩
  · exact (hf.panel hy' _).of_le (by simp)
  · have cd : ContinuousAt (fun z => 1 + SO.ang h ⬝ᵥ θ z) (s, x) :=
      continuousAt_const.add (continuousAt_const.dotProduct hc.continuousAt)
    filter_upwards [ht.snd.continuousAt.eventually_lt
      (cdComp (x := (s, x)) contDiffAt_fst (hf.top i)).continuousAt hy',
      hx'.continuousAt.eventually_ne hx, cd.eventually_ne hd] with z hy hz hd
    refine ⟨hy, ?_⟩
    have ha : SO.ang (H z) = dir (sp z.2) := SO.param_proj h (rad_dir hz) hd
    rw [Panel.atFrame, ha]
    exact (d z.1).point_loc _ hz

theorem core_local (d : ∀ s, (F s).Dry) (hx : x ∈ (F s).Core i (-3.7)) :
    ∀ᶠ z : ℝ × V 4 in 𝓝 (s, x), z.2 ∈ (F z.1).Core i (-3.7) :=
  (continuousAt_snd.eventually (((F s).isOpen_core i _).mem_nhds hx)).mono fun z hz =>
    ((d z.1).core_iff i le_rfl).mpr (((d s).core_iff i le_rfl).mp hz)

theorem cd_flat (hf : SoftAt F s) (i) :
    ContDiffAt ℝ ∞ (fun v => flat (F v) i) s :=
  ((hf.D i).matrix_transpose.matrix_mul contDiffAt_const).matrix_mul (hf.D i)

/-! ## Some radial facts for the realizations -/

theorem highAt (d : (F s).Dry) (hf : SoftAt F s)
    {n : ℕ} (hx : (F s).Regular n x) (hy : t.2 < (F s).top i)
    (e : ((F s).panel i).atFrame t h = x) :
    Radial.RegularAt n (fun v => (F v).p.rad i) s t.2 := by
  by_cases c : t.2 = (F s).p.c i
  · exact hf.pair.high n i _ (hx.small i ⟨t, c, h, e⟩) hy
  · exact (hf.pair.low n i _ hy).regular (d.q_ne c hy)

theorem gas_near_bridge (d : S.Dry) (live : S.p.Live)
    (hy : t.2 < S.top i) (hl : S.p.c i - 0.05 ≤ t.2) :
    ∃ z > 0, 0 < (S.p.rad i).f t.2 z := by
  obtain ⟨e, lo, hi⟩ := exists_between (d.pair.ehi_bounds i).1
  let q := (S.p.rad i).q t.2
  let z := e + Real.sqrt (e^2 + 2*q)
  have hq : -1 < q := d.pair.q_near i _ hl hy
  have he' : 3 < e ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt lo)).mp lo
  have hz : 0 < z :=
    add_pos_of_pos_of_nonneg ((Real.sqrt_nonneg _).trans_lt lo) (Real.sqrt_nonneg _)
  have he : Radial.energy ((S.p.rad i).q t.2) z = e := by
    change Radial.energy q z = e
    rw [Radial.energy, div_eq_iff hz.ne']
    unfold z
    rarith [Real.sq_sqrt (show 0 ≤ e^2 + 2*q by linarith only [he', hq])]
  have gas := d.pair.gas i _ hy z hz
  dsimp only at gas
  rw [he] at gas
  exact ⟨z, hz, gas.mpr ⟨live, Or.inl ⟨lo, hi⟩⟩⟩

/-! ## Pointwise construction -/

def profile (S : Box) (i : Bool) (t : ℝ × ℝ) (z : ℝ) := exp (-t.1) * (S.p.rad i).f t.2 z

abbrev Seen (S : Box) (x : V 4) (L : Lamp) (i : Bool) (t : ℝ × ℝ) (h : SO) :=
  L.Seen x ((S.panel i).frame t h) (S.q i t.2) (S.a i t) (sign i) (profile S i t)

structure Placed (S : Box) (x : V 4) (L : Lamp) : Prop where
  zero : x = 0 → L.metric = 0 ∧ L.root = 0
  axis : sp x = 0 → ∀ {i}, x ∈ port i → L.mat = flat S i ∧ L.root = 0
  seen : ∀ {i t h}, t.2 < S.top i → (S.panel i).atFrame t h = x → Seen S x L i t h

section
variable {L : Lamp} (d : S.Dry)
include d

theorem same (w : Seen S x L i t h) (hy : t.2 < S.top i) {t' h'}
    (e : (S.panel i).atFrame t h = (S.panel i).atFrame t' h') : Seen S x L i t' h' := by
  obtain ⟨rfl, he⟩ := d.injective i univ trivial trivial e
  exact w.rel (d.regular_one hy h) he

theorem opposite (w : Seen S x L i t h) (hy : t.2 < S.top i) (hl : S.p.c i < t.2) :
    Seen S x L (!i) (t.1 - S.p.w i t.2, S.p.Y - t.2) h := by
  have m := d.pair.matching _ _ hl hy
  unfold Seen
  rw [sign_not, d.a_match hl hy]
  have hf : (S.panel (!i)).frame (t.1 - S.p.w i t.2, S.p.Y - t.2) h =
      (S.panel i).frame t h * swapFrame (S.q i t.2) := by
    rw [d.frame_match hl hy, mul_assoc, swapFrame_mul, mul_one]
  dsimp only [q]
  rw [hf, m.q]
  refine w.swap (d.q_pos hl hy) ?_
  intro z hz
  dsimp only [profile, q]
  rw [m.f z hz, ← mul_assoc, ← Real.exp_add, neg_sub, sub_eq_add_neg,
    add_comm (S.p.w i t.2), add_neg_cancel_right]

theorem transfer (w : Seen S x L i t h) (hy : t.2 < S.top i)
    {j t' h'} (hy' : t'.2 < S.top j)
    (e : (S.panel i).atFrame t h = (S.panel j).atFrame t' h') :
    Seen S x L j t' h' := by
  rcases sides i j with rfl | rfl
  · exact same d w hy e
  · have hh := (d.domain_other i t h (Iio (S.top (!i)))).mp ⟨t', hy', h', e.symm⟩
    have hl := (S.lt_top_other i).mp hh
    exact same d (opposite d w hy hl) hh ((d.atFrame_match hl hy h).symm.trans e)

theorem exists_axis (he : sp x = 0) : ∃ L, Placed S x L := by
  have no (i t h) : (S.panel i).atFrame t h ≠ x :=
    fun e => d.sp_ne i t h (e.symm ▸ he)
  by_cases hx : x = 0
  · exact ⟨⟨0, 0⟩, fun _ => ⟨rfl, rfl⟩,
      fun _ _ hp => False.elim (port_subset _ hp hx), fun _ e => (no _ _ _ e).elim⟩
  obtain ⟨i, hp, -⟩ := own_exists hx
  refine ⟨⟨EAlg.ten (flat S i), 0⟩, fun e => (hx e).elim, ?_, fun _ e => (no _ _ _ e).elim⟩
  intro _ j hj
  rw [port_unique he hp hj]
  exact ⟨EAlg.mat_ten_of_isSymm (flat_sliced d i).isSymm, rfl⟩

theorem exists_placement (x) : ∃ L, Placed S x L := by
  by_cases he : sp x = 0
  · exact exists_axis d he
  obtain ⟨i, t, h, hr, hy, rfl⟩ := dominant d he
  let L := Lamp.make ((S.panel i).atFrame t h) ((S.panel i).frame t h) (S.q i t.2)
    (S.a i t) (sign i) (profile S i t)
  have hx := S.atFrame_ne i t h
  have w : Seen S ((S.panel i).atFrame t h) L i t h :=
    Lamp.seen_make hx (cart (g := fun _ => L.metric) d hr
      (Lamp.frame_make (d.regular hy h).det (d.a_pos hy)))
  exact ⟨L, fun e => (hx e).elim, fun e => (he e).elim,
    fun hy' e => transfer d w hy hy' e.symm⟩

end

abbrev lamp (S : Box) (x : V 4) : Lamp := ⟨S.g x, S.root x⟩

structure Painted (S : Box) : Prop extends S.Dry where
  place : ∀ x, Placed S x (lamp S x)

section
local instance : Nonempty Lamp := ⟨⟨0, 0⟩⟩

def pick (S : Box) (x : V 4) := Classical.epsilon (Placed S x)

def paint (S : Box) : Box :=
  { S with g := fun x => (pick S x).metric, root := fun x => (pick S x).root }

theorem painted (d : S.Dry) : Painted (paint S) where
  toDry := { d with }
  place x :=
    let h : Placed S x (pick S x) := Classical.epsilon_spec (exists_placement d x)
    { h with }

theorem paint_soft (hf : SoftAt F s) : SoftAt (paint ∘ F) s :=
  { hf with }
end

/-! ## Scene: symmetries, flat core, positivity, both chamber views -/

namespace Painted
variable (P : Painted S)
include P

theorem zero : S.g 0 = 0 ∧ S.root 0 = 0 :=
  (P.place 0).zero rfl

theorem axis (he : sp x = 0) (hp : x ∈ port i) :
    met S.g x = flat S i ∧ S.root x = 0 :=
  (P.place x).axis he hp

theorem seen (hy : t.2 < S.top i) (h) :
    Seen S ((S.panel i).atFrame t h) (lamp S ((S.panel i).atFrame t h)) i t h :=
  (P.place _).seen hy rfl

theorem root_axis (he : sp x = 0) : S.root x = 0 := by
  by_cases hx : x = 0
  · exact hx.symm ▸ P.zero.2
  obtain ⟨_, hp, -⟩ := own_exists hx
  exact (P.axis he hp).2

theorem core (hx : x ∈ S.Core i (-3.7)) : met S.g x = flat S i ∧ S.root x = 0 := by
  by_cases he : sp x = 0
  · exact P.axis he hx.1
  obtain ⟨t, hy, h, rfl⟩ := (P.core_domain i _ he).mp hx
  rw [mem_Iio] at hy
  have ht := hy.trans (P.core_lt_top i)
  have w := P.seen ht h
  have hc := P.pair.core i t.2 (by darith [hy])
  refine ⟨w.toFrameEq.unique ⟨P.a_pos ht, ?_⟩, w.dark (by simp [profile, hc.f])⟩
  have D := Panel.frame_transform (Q := garden) (R := 1) (v := 0) (M := S.D i)
    (P.regular_one ht h) (by
      filter_upwards [continuousAt_snd.eventually (gt_mem_nhds hy)] with u hu g
      rw [one_mul, add_zero]
      exact (P.D_atFrame i hu.le g).symm)
  rw [one_mul, add_zero] at D
  rw [flat, ← pull_mul, ← D, a, hc.R, q, hc.q]
  exact (view_garden (show t.2 ≠ 0 by darith [hy]) h).eqn

theorem root_good (x) : Gas.Profile 1 (S.root x) ∧ ∀ v, 0 ≤ S.root x v := by
  by_cases he : sp x = 0
  · rw [P.root_axis he]; exact ⟨.zero, fun _ => le_rfl⟩
  obtain ⟨i, t, h, -, hy, rfl⟩ := dominant P.toDry he
  have w := P.seen hy h
  exact ⟨w.profile, w.nonneg fun z _ =>
    mul_nonneg (Real.exp_pos _).le ((P.pair.frozen _ _ hy).f_nonneg z)⟩

theorem spin (k : SO) (x) :
    pull (met S.g (SO.spin k *ᵥ x)) (SO.spin k) = met S.g x ∧
      ∀ v, S.root (SO.spin k *ᵥ x) (k.1 *ᵥ v) = S.root x v := by
  by_cases he : sp x = 0
  · have e : SO.spin k *ᵥ x = x := by
      rw [k.spin_mulVec, he, Matrix.mulVec_zero, ← he, tx_sp]
    rw [e, P.root_axis he]
    refine ⟨?_, fun _ => rfl⟩
    by_cases hx : x = 0
    · rw [hx, met, P.zero.1, map_zero, zero_pull]
    obtain ⟨_, hp, -⟩ := own_exists hx
    rw [(P.axis he hp).1, flat_spin]
  obtain ⟨i, t, h, -, hy, rfl⟩ := dominant P.toDry he
  have w := P.seen hy h
  have w' := P.seen hy (k * h)
  unfold Seen at w'
  rw [S.radial i k, P.frame_spin hy] at w'
  exact ⟨w.toFrameEq.unique (G' := _) ⟨w'.pos, by rw [← pull_mul]; exact w'.eqn⟩ |>.symm,
    w.spin w'⟩

theorem css_exp (x) (s : ℝ) : lamp S (exp (-s) • x) = lamp S x := by
  by_cases he : sp x = 0
  · by_cases hx : x = 0
    · rw [hx, smul_zero]
    obtain ⟨i, hp, -⟩ := own_exists hx
    have hp' : exp (-s) • x ∈ port i := by
      rw [← into_outof hp, ← into_shift]
      exact into_mem _ _
    obtain ⟨m, r⟩ := P.axis he hp
    obtain ⟨m', r'⟩ := P.axis (by rw [sp_smul, he, smul_zero]) hp'
    exact Lamp.ext (m'.trans m.symm) (r'.trans r.symm)
  obtain ⟨i, t, h, -, hy, rfl⟩ := dominant P.toDry he
  have ea : S.a i (t.1 + s, t.2) = exp (-s)^2 * S.a i t := by
    dsimp only [a]
    rw [add_comm, neg_add, Real.exp_add, mul_div_assoc, mul_pow]
  have ef : profile S i (t.1 + s, t.2) = (fun z => exp (-s) * profile S i t z) := by
    funext z
    dsimp only [profile]
    rw [add_comm, neg_add, Real.exp_add, mul_assoc]
  have w := P.seen (t := (t.1 + s, t.2)) hy h
  unfold Seen at w
  rw [P.similar, P.frame_shift hy, ea, ef] at w
  exact w.unique ((P.seen hy h).scale (Real.exp_pos _))

theorem css {c : ℝ} (hc : 0 < c) (x) : lamp S (c • x) = lamp S x := by
  simpa only [neg_neg, Real.exp_log hc] using P.css_exp x (-Real.log c)

theorem atFrame (hy : t.2 < S.top i) (h) : AtFrame S S.g i t h :=
  (P.seen hy h).toFrameEq

theorem base : ∀ i, Base (face i S.g) := by
  apply do_base P.toDry P.atFrame
  intro x hx he
  obtain ⟨_, hp, -⟩ := own_exists hx
  rw [(P.axis he hp).1]
  exact flat_sliced P.toDry _

theorem scene : S.Scene where
  base := P.base
  g_zero := P.zero.1
  css hc x := congrArg Lamp.metric (P.css hc x)
  spin k x := (P.spin k x).1
  root_profile x := (P.root_good x).1
  root_nonneg x := (P.root_good x).2
  root_zero := P.zero.2
  root_css hc x := congrArg Lamp.root (P.css hc x)
  root_spin k x := (P.spin k x).2
  met_core _ _ hx := (P.core hx).1
  root_core _ _ hx := (P.core hx).2
  view _ _ hy h := (P.seen hy h).toView
  arc _ _ hy h := (P.seen hy h).arc
  chamber _ _ hr h := chamber P.toDry hr (P.atFrame (P.zone hr) h)

end Painted

/-! ## Field equations -/

namespace Painted
variable (P : Painted S)
include P

theorem plays (hy : t.2 < S.top i)
    (hs : t.2 = S.p.c i → S.p.Small i 2) :
    Lamp.Plays (lamp S) (S.panel i) (S.p.rad i).pulse (sign i) t := by
  have hx := P.regular_atFrame le_rfl hy 1 hs
  have h := highAt P.toDry P.soft hx hy (h := 1) rfl
  obtain ⟨hr, hv, _⟩ := h.pulse_solution le_rfl
    ((gt_mem_nhds hy).mono fun y hy => P.pair.frozen _ _ hy)
    (P.pair.dl _ _ hy)
  refine ⟨hr.toBaseRegular, hv, (P.R_pos hy).ne', fun h => ?_⟩
  exact (P.seen hy h).congr (by
    intro z _
    rw [(P.pair.frozen _ _ hy).pulse_f]
    rfl)

variable [DisplayAPI]

theorem play (hy : t.2 < S.top i)
    (hs : t.2 = S.p.c i → S.p.Small i 2) (h) :
    Lamp.Laws (met S.g) S.root ((S.panel i).atFrame t h) ∧
      ∀ z, (S.p.rad i).f t.2 z ≠ 0 → Coord.ricci (met S.g) ((S.panel i).atFrame t h) ≠ 0 := by
  have near : ∀ᶠ y in 𝓝 t.2, y = S.p.c i → S.p.Small i 2 := by
    by_cases e : t.2 = S.p.c i
    · exact .of_forall fun _ _ => hs e
    exact (eventually_ne_nhds e).mono fun _ hy ey => (hy ey).elim
  obtain ⟨laws, lit⟩ := Lamp.play ((P.regular hy h).of_le (by decide))
    ((continuousAt_snd.eventually (near.and (gt_mem_nhds hy))).mono fun _ ht =>
      P.plays ht.2 ht.1)
  exact ⟨laws, fun z hz => lit z (by rwa [(P.pair.frozen _ _ hy).pulse_f])⟩

theorem laws (hx : S.Regular 2 x) : Lamp.Laws (met S.g) S.root x := by
  by_cases he : sp x = 0
  · obtain ⟨i, hi⟩ := P.cover_axis hx.ne he
    have h : ∀ᶠ y in 𝓝 x, y ∈ S.Core i (-3.7) :=
      (S.isOpen_core i _).mem_nhds (hi _)
    apply Lamp.vacuum (h.mono fun _ hy => (P.core hy).2)
    have e : met S.g =ᶠ[𝓝 x] fun _ => flat S i := h.mono fun _ hy => (P.core hy).1
    rw [Coord.ricci_congr e, Coord.ricci_const]
    rfl
  obtain ⟨i, t, h, -, hy, rfl⟩ := dominant P.toDry he
  exact (P.play hy (fun ht => hx.small _ ⟨t, ht, h, rfl⟩) h).1

theorem music : S.Music where
  liouville hx := (P.laws hx).liouville
  ricci hx := (P.laws hx).ricci
  einstein hx := (P.laws hx).einstein
  lit live i u hu := by
    replace hu : rad (sp u) ∈ Icc 0.099 0.13 ∧ rad (sp u) ≠ 0.1 := by
      rcases hu with h|⟨lo,hi⟩
      · rw [h]; norm_num
      · exact ⟨⟨by darith [lo], hi⟩, (lt_of_lt_of_le (by norm_num) lo).ne'⟩
    obtain ⟨t, h, rfl⟩ := chamberHit P.toDry
      (u := u) (rad_pos_iff.mp (by darith [hu.1.1])) i
    rw [P.portal_rad] at hu
    have hy : t.2 < S.top i := P.zone (by darith [hu.1.2])
    have hl : S.p.c i - 0.05 ≤ t.2 := by
      have hlow := (P.le_radius i (by norm_num)).mp hu.1.1
      rw [P.height_mark i (by constructor <;> norm_num)] at hlow
      darith [hlow]
    have hn : t.2 ≠ S.p.c i := fun e => hu.2 (by rw [e, P.radius_c])
    obtain ⟨z, _, hz⟩ := gas_near_bridge P.toDry live hy hl
    exact (P.play hy (fun e => (hn e).elim) h).2 z hz.ne'

end Painted

/-! ## Continuity and smoothness -/

private theorem contComp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun x => g (f x)) x := hg.comp hf

section
variable (p : ∀ s, Painted (F s))
include p

theorem axis_local (hx : x ≠ 0) (he : sp x = 0) :
    ∃ i, ∀ᶠ z : ℝ × V 4 in 𝓝 (s, x),
      met (F z.1).g z.2 = flat (F z.1) i ∧ (F z.1).root z.2 = 0 := by
  obtain ⟨i, hi⟩ := (p s).cover_axis hx he
  exact ⟨i, (core_local (fun u => (p u).toDry) (hi _)).mono fun _ hz => (p _).core hz⟩

theorem cont_met (hf : SoftAt F s) (hx : x ≠ 0) :
    ContinuousAt (fun z => met (F z.1).g z.2) (s, x) := by
  by_cases he : sp x = 0
  · obtain ⟨i, hi⟩ := axis_local (s := s) p hx he
    exact (cdComp (x := (s, x)) contDiffAt_fst (cd_flat hf i)).continuousAt.congr
      (hi.mono fun _ h => h.1.symm)
  obtain ⟨i, T, H, ct, cA, h⟩ := patch (fun u => (p u).toDry) hf he
  have hy := h.self_of_nhds.1
  have low := hf.pair.low 2 i _ hy
  have ct' := ct.continuousAt
  have cy := continuousAt_fst.prodMk ct'.snd
  have cq := (contDiff_baseMat (k := ∞)).continuous.continuousAt.comp (contComp cy low.q)
  have ca := (ct'.fst.neg.rexp.div (contComp cy low.R) ((p s).R_pos hy).ne').pow 2
  have cinv := cA.continuousAt.matrix_inv ((p s).regular hy _).det
  apply ((cinv.matrix_transpose.matrix_mul (ca.smul cq)).matrix_mul cinv).congr
  filter_upwards [h] with z hz
  exact ((p z.1).place z.2 |>.seen hz.1 hz.2).toFrameEq.unpack.symm

theorem cont (hf : SoftAt F s) (hx : x ≠ 0) :
    ContinuousAt (fun z => (F z.1).g z.2) (s, x) :=
  (contComp (cont_met p hf hx) EAlg.ten.continuous.continuousAt).congr
    (.of_forall fun _ => EAlg.ten_mat _)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {a : D} {γ : D → ℝ × V 4} {v : D → V 3} {n : ℕ}

theorem cd_lamp (hf : SoftAt F (γ a).1)
    (hx : (F (γ a).1).Regular n (γ a).2)
    (c : ContDiffAt ℝ n γ a) (cv : ContDiffAt ℝ n v a) :
    Lamp.Soft n (fun b => lamp (F (γ b).1) (γ b).2) v a := by
  have hn := Stage.nat_le_top n
  by_cases he : sp (γ a).2 = 0
  · obtain ⟨i, hi⟩ := axis_local (s := (γ a).1) p hx.ne he
    have h := c.continuousAt.eventually hi
    refine ⟨Lamp.cd_metric_iff.mpr ?_, contDiffAt_const (c := (0 : ℝ))
      |>.congr_of_eventuallyEq (h.mono fun _ h => congrFun h.2 _)⟩
    exact (cdComp c.fst ((cd_flat hf i).of_le hn)).congr_of_eventuallyEq
      (h.mono fun _ h => h.1)
  obtain ⟨i, T, H, cT, cA, h⟩ := patch (fun u => (p u).toDry) hf he
  have high := highAt (p _).toDry hf hx h.self_of_nhds.1 h.self_of_nhds.2
  have ct := cdComp c (cT.of_le hn)
  have cy := c.fst.prodMk ct.snd
  have hγ := c.continuousAt.eventually h
  have ca := (ct.fst.neg.exp.div (cdComp cy high.R)
    ((p _).R_pos h.self_of_nhds.1).ne').pow 2
  refine Lamp.soft (σ := sign i)
    (f := fun b => profile (F (γ b).1) i (T (γ b))) hn ?_ c.snd cv
    (cdComp c (cA.of_le hn)) (cdComp cy high.q) ca ?_
  · exact hγ.mono fun b hb => ((p _).place _).seen hb.1 hb.2
  · let r := fun b => (F (γ b).1).p.rad i
    have d : Lamp.Density n (fun b => (r b).f (T (γ b)).2) a := by
      refine ⟨fun b u => (r b).pulse.gas (T (γ b), u), 10000^2, ?_, ?_⟩
      · exact fun _ hu => cdComp (c.fst.prodMk (ct.prodMk hu))
          (high.cd_pulse_gas hx.order _)
      · filter_upwards [hγ] with b hb
        exact ⟨((p _).pair.frozen _ _ hb.1).pulse_support,
          fun _ hz => Radial.f_eq_pulse_gas _ _ hz⟩
    exact d.mul_left ct.fst.neg.exp

theorem smoothAt (hf : SoftAt F s) : SmoothAt F s where
  toSoftAt := hf
  cont := cont p hf
  g {_} {x} hx := (cd_lamp (γ := id) (a := (s, x)) p hf hx contDiffAt_id
    (contDiffAt_const (c := 0))).metric
  root {_} {x} hx v := (cd_lamp (γ := fun z => (z.1, z.2.1)) (a := (s, x, v)) p hf hx
    (contDiffAt_fst.prodMk contDiffAt_snd.fst) contDiffAt_snd.snd).root

end

theorem Painted.valid [DisplayAPI] (P : Painted S) : S.Valid :=
  ⟨P.toDry, P.scene, P.music, smoothAt (fun _ => P) P.soft⟩

/-- Place paired radial solutions on the Cartesian cylinder,
also for smooth paths of such solutions. -/
public theorem boxes [DisplayAPI] : Boxes := by
  obtain ⟨F, pair, dry, soft⟩ := exists_dry
  exact ⟨paint ∘ F, pair, fun hp => (painted (dry hp)).valid,
    fun hv hs s => smoothAt (fun t => painted (dry (hv t)))
      (paint_soft (soft hv (hs s)))⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Box.Construction.boxes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.Construction
