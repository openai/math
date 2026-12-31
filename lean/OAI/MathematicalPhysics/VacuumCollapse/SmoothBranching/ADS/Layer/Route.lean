module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Harbor

/-!
# The passage from seam to wall

Domains for assembling the last piece in canvas coordinates.
Use times

* p₀ in canvas (call this s),
* T in the incident PEC (zero on its ledge bottom),
* R in the reflecting PEC (zero on its sill bottom).

Top constraints use a little slack in both PECs and are strictly spacelike
where active. `bar` binds for negative R, `tilted` for positive R.

This file: ADh3 (from S/the seam on) + deployment of ADh4 and ADi1–2 +
pasting. `makeCargo` at the end: the result `Cargo` contains one metric,
with estimates, ready to be outfitted as a single Piece.

Assume `Surveyed`, in particular reference estimates and navigable charts.
Here is the map in terms of U, X and Z, with directions taken to be
the chart labels; X = ζ Z. We work with a standard `Plan`; `a`, ledge
graph `b(X)` and horizon length D are all standard.
`spot` asks where a canvas point falls on the (U,X) map; `dock` likewise
for (U,Z).

* `rear`, T ≤ 0, i.e. U ≤ b(X). Supply from the comparator and leg.
* `mid`, T ≥ 0 and R ≤ 0, i.e. b(X) ≤ U ≤ a + Z. Incident evolution.
* `right`, R ≥ 0. Reflecting evolution.

All regions are closed and inside K, so subject to the same ceiling.
We use upper graphs intersecting exactly on the guard R = 0.
The result is like joining two pieces with cut-back tops
(end of ADi2), but avoiding issues of a short residual facet of the guard.

The domain calculations can be done in large part over ℝ (`Voyage`).
On `rear` we look at `Early` even with room to spare; on `mid` always
in `rise`; on `right` always in `chamber`. We also record that K has
plenty of room for the ray propagation and wall reading
(`Ok.incident_has`, `Ok.layer_has`).

For the construction:

1. `supply` for the region before incident propagation works also
   on the ledge, *including* points before arrival of the pulse strip.
   `Loaded` shows agreement with the appropriate input, with margins.
2. `Sailing.incoming` sets up the incident propagation via FluxAPI;
   use RiseAPI.
3. `RisingSea.prepared` takes this solution on the sill, i.e. already
   covering a bit of guard time; amplifies and reads the curvature
   via FluxAPI. The whole axial segment is available (`Ok.segment`).
   We can also read amplified curvature for `supply` by a degenerate
   instance. Now use ReflectAPI.
4. `Stock.pack` glues all three. In this setup with overlap solutions,
   the joins are exact:
   * T = 0, incident agrees on neighborhoods;
   * R = 0, reflecting agrees on one-sided neighborhoods
     (i.e. on the nonnegative side of the wall, *both* sides of R = 0).
   This suffices for regularity and for equality of jets at the wall too.
5. `Onward.cargo`. Check estimates on the glued metric.

The result is in fixed canvas gauge (marking on the boundary);
time orientation and the temporal/exit argument come separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

section
open scoped DecArith RealArith
open Set Filter
open Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable [Request] [Design]

namespace Plan
section
variable [Moment] (L : Plan) (n : Nav)

/-- Incident locator in tag coordinates. -/
def spot := L.inc.locate n

/-- Reflecting locator in tag coordinates. -/
def dock := L.ref.locate n

def T (p : V 4) := L.first.T (L.spot n p)
def R (p : V 4) := L.lateTime (L.dock n p)

def bar (p : V 4) := L.cap 8 (L.spot n p)
def tilted (p : V 4) := L.bar n p + L.η * L.R n p

/-- Basic domain; margin before the final top. -/
structure Run (p : V 4) : Prop where
  box : sp p ∈ Layer.box
  enter : 2 * r0 ≤ p 0
  depth_le : depth (L.spot n p) ≤ 0.506
  top : L.spot n p 0 ≤ L.upper 80 (L.spot n p)

/-- Where the pre-supplied solution suffices. -/
structure Early (p : V 4) : Prop extends L.Run n p where
  early : L.spot n p 0 ≤ L.b (depth (L.spot n p)) + 1

/-- Final domain. -/
structure Kept (p : V 4) : Prop extends L.Run n p where
  topI : L.bar n p ≤ 0
  topR : L.tilted n p ≤ 0

def K := {p | L.Kept n p}
def bottom := {p ∈ L.K n | p 0 = 2 * r0}

/-- Scale margins used in identifying regions. -/
structure Voyage : Prop extends L.Ok 0 where
  nav : n.Sound
  wide : 4 * r0 < π / 2
  timing (y : V 3) (hy : y ∈ box) : |n.shoot y 0 - rad y| < 0.005 * r0
  mlo : -(0.005 * r0) < m * (L.b₀ - 1)
  mhi : m * (L.a + L.D) < 0.005 * r0
  shallow : L.inc.toRadius 0.506 < 1.98 * r0
  start : 2.1 * r0 < L.inc.toRadius 0.45
  split : L.inc.toRadius 0.34 < 3 * r0
  shortB : L.b (zeta * L.D) < L.b₀ + 1
  short : zeta * L.D < 0.32

end
end Plan

section
variable [Scene]

/-- Final compact metric on K before attaching time orientation. -/
structure Cargo (L : Plan) (smooth : Bool) (k : ℕ) (n : Hy Nav) (g F : Hy Rep) : Prop where
  coast : Ev (∀ p ∈ L.K n, Coast (grade smooth k) F p)
  trust : Ev (∀ p ∈ L.K n, L.T n p ≤ 0 → Trust (grade smooth k) F p)
  base : Ev (∀ p ∈ L.bottom n, Match F g p)
  incident (t : Hy (V 4)) (z : V 4) (ht : IncidentTag t z)
      (hp : Ev (L.inc.point n t ∈ L.K n)) (hr : Ev (L.R n (L.inc.point n t) ≤ 0)) :
    NearJet k (L.inc.atTag (L.inc.boost n F)) (fun _ => eta 4) t z
  layer (t : Hy (V 4)) (z : V 4) (ht : ExteriorTag t z)
      (hp : Ev (L.ref.point n t ∈ L.K n)) :
    L.Shows k (L.ref.boost n F) t z L.w.profile

class CargoAPI : Prop where
  make {L : Plan} {smooth : Bool} {k j : ℕ} {n : Hy Nav} {B g : Hy Rep}
      (hk : 30 ≤ k) (hj : 10^10 * k ≤ j) (ho : L.Ok j) (hB : Ahead B)
      (hn : Surveyed L n B) (hg : LegEnd smooth j L.w B g) :
    ∃ F : Hy Rep, Cargo L smooth k n g F

end

namespace Plan
variable [Moment]
variable {L : Plan} {n : Nav} {p : V 4}

lemma Kept.mem (hp : L.Kept n p) : p ∈ L.K n := hp
lemma kept (hp : p ∈ L.K n) : L.Kept n p := hp

lemma dock_time (L : Plan) (n : Nav) (p : V 4) :
    L.dock n p 0 = L.spot n p 0 := rfl

namespace Voyage

/-! ### Reading tags -/

variable (v : L.Voyage n)
include v

lemma si (hp : sp p ∈ box) : L.inc.Link n (L.spot n p) p :=
  v.reg_inc.link_back v.nav hp

lemma dr (hp : sp p ∈ box) : L.ref.Link n (L.dock n p) p :=
  L.reg_ref.link_back v.nav hp

lemma flanged (hp : sp p ∈ box) :
    |p 0 - m * (L.spot n p) 0 - radius p| < 0.005 * r0 := by
  have hb := v.si hp
  have he := hb.pair.rad_eq
  have hr : L.inc.ray (L.spot n p) ∈ box := by
    rwa [box, mem_ofPred_eq, ← he]
  rw [hb.time, add_sub_cancel_right, radius, he]
  exact v.timing _ hr

lemma nonneg (hp : sp p ∈ box) : 0 ≤ depth (L.spot n p) :=
  (v.si hp).depth_nonneg.mpr hp.2

lemma ref_nonneg (hp : sp p ∈ box) : 0 ≤ depth (L.dock n p) :=
  (v.dr hp).depth_nonneg.mpr hp.2

lemma unit (hp : sp p ∈ box) : rad (angle (L.spot n p)) = 1 :=
  rad_angle (v.si hp).pos

lemma focus (hp : sp p ∈ box) : Focus (L.dock n p) :=
  Focus.of_nonneg (v.ref_nonneg hp)

lemma zoom_spot (hp : sp p ∈ box) : zoom (L.dock n p) = L.spot n p := by
  unfold zoom
  rw [← (v.dr hp).depth_eq, ← (v.dr hp).dir_eq, ← L.depth_zoom]
  rfl

lemma dock_angle (hp : sp p ∈ box) :
    angle (L.dock n p) = angle (L.spot n p) := by
  rw [← v.zoom_spot hp, (v.focus hp).angle_zoom]

lemma spot_depth (hp : sp p ∈ box) :
    depth (L.spot n p) = zeta * depth (L.dock n p) := by
  rw [← v.zoom_spot hp, (v.focus hp).depth_zoom]

/-- In the leg annulus navigation preserves the angle exactly. -/
lemma leg (hp : sp p ∈ box) (hr : radius p ≤ 3.2 * r0) :
    ret p = L.spot n p 0 ∧ angle p = angle (L.spot n p) := by
  have e := (v.nav.leg (sp p) hp hr).eq_of_nhds
  have hl := (v.nav.source (sp p) hp).self_of_nhds.2.2
  rw [e, sp_tx] at hl
  constructor
  · rw [← (v.si hp).U_eq, Nav.U, hl, e, tx_zero]; rfl
  · rw [← (v.si hp).dir_eq, hl]; rfl

/-! ### Run -/

lemma high_run (hp : L.Run n p) : L.spot n p 0 ≤ L.high 81 (angle (L.spot n p)) :=
  hp.top.trans (v.upper_high (hp.depth_le.trans_lt (by darith)) (by rarith)).le

lemma end_bound (hp : L.Run n p) : L.spot n p 0 < L.a + L.D - 1 :=
  (v.high_run hp).trans_lt (by darith [v.high_end (v.unit hp.box) (show 81 ≤ 100 by rarith)])

lemma time_bound (hp : sp p ∈ box) (hu : L.spot n p 0 ≤ L.a + L.D) :
    p 0 < radius p + 0.01 * r0 := by
  darith [(abs_lt.mp (v.flanged hp)).2, mul_le_mul_of_nonneg_left hu m_pos.le, v.mhi]

lemma room (hp : L.Run n p) : Room p := by
  have hu : L.spot n p 0 ≤ L.a + L.D := by darith [v.end_bound hp]
  exact ⟨hp.box.2, by darith [hp.enter, r0_pos],
    by darith [v.time_bound hp.box hu, r0_pos]⟩

lemma tight (hp : sp p ∈ box) (hs : 2 * r0 ≤ p 0) (hu : L.spot n p 0 ≤ L.a + L.D) :
    1.96 * r0 < radius p ∧ depth (L.spot n p) < 0.506 := by
  have hlo : 1.98 * r0 < radius p := by darith [v.time_bound hp hu, r0_pos, hs]
  refine ⟨by darith [hlo, r0_pos], v.reg_inc.radius_anti.lt_iff_gt.mp ?_⟩
  exact v.shallow.trans (show 1.98 * r0 < L.inc.x _ from (v.si hp).radius_eq ▸ hlo)

lemma inner (hp : L.Run n p) :
    1.96 * r0 < radius p ∧ depth (L.spot n p) < 0.506 :=
  v.tight hp.box hp.enter (by darith [v.end_bound hp])

lemma enters (hp : sp p ∈ box) (hu : L.b₀ - 1 ≤ L.spot n p 0)
    (hd : depth (L.spot n p) ≤ 0.45) : 2 * r0 < p 0 := by
  have he : 2.1 * r0 < radius p := by
    rw [(v.si hp).radius_eq]
    exact v.start.trans_le (v.reg_inc.radius_anti.antitone hd)
  darith [(abs_lt.mp (v.flanged hp)).1, he, mul_le_mul_of_nonneg_left hu m_pos.le, v.mlo,
    r0_pos]

lemma beyond (hp : L.Run n p) (ht : 0 ≤ L.T n p) :
    L.b₀ ≤ L.spot n p 0 ∧ depth (L.spot n p) < 0.45 ∧ 2 * r0 < p 0 := by
  have he := v.first_nonneg.mp ht
  have hu := (v.bottom_le (v.nonneg hp.box)).trans he
  have hd := v.mono_b.lt_iff_lt.mp ((he.trans (v.high_run hp)).trans_lt
    ((v.high_gap (by rarith)).trans (by darith [v.late _ (v.unit hp.box)] :
      _ < L.b 0.45)))
  exact ⟨hu, hd, v.enters hp.box (by darith [hu]) hd.le⟩

end Voyage

lemma R_eq (L : Plan) (n : Nav) (p : V 4) :
    L.R n p = L.spot n p 0 - L.a - depth (L.dock n p) := rfl

namespace Voyage
variable (v : L.Voyage n)
include v

lemma T_pos : 0 < L.T n p ↔ L.b (depth (L.spot n p)) < L.spot n p 0 := by
  have hc := inv_pos.mpr (mul_pos (show (0:ℝ) < 2 by rarith) v.C_pos)
  rw [T, v.first_T, mul_pos_iff_of_pos_left hc, sub_pos]

lemma early_of_T (hp : L.Run n p) (ht : L.T n p ≤ 0) : L.Early n p :=
  ⟨hp, by darith [le_of_not_gt (mt v.T_pos.mpr (not_lt.mpr ht))]⟩

lemma T_before_R (hp : L.Run n p) (hr : 0 ≤ L.R n p) : 0 < L.T n p := by
  rw [R_eq] at hr
  have hd : depth (L.dock n p) < L.D := by darith [hr, v.end_bound hp]
  have hs : depth (L.spot n p) < zeta * L.D := by
    rw [v.spot_depth hp.box]
    exact mul_lt_mul_of_pos_left hd zeta_pos
  refine v.T_pos.mpr (((v.mono_b hs).trans v.shortB).trans ?_)
  unfold a at hr
  darith [hr, v.ref_nonneg hp.box]

lemma R_neg (hp : L.Run n p) (ht : L.T n p ≤ 0) : L.R n p < 0 :=
  lt_of_not_ge (fun hr => (v.T_before_R hp hr).not_ge ht)

lemma kept_rise (hp : L.Kept n p) (ht : 0 ≤ L.T n p) (hr : L.R n p ≤ 0) :
    L.spot n p ∈ L.rise := by
  refine ⟨⟨v.nonneg hp.box, by darith [(v.beyond hp.toRun ht).2.1]⟩, v.first_nonneg.mp ht,
    (sub_nonpos.mp hp.topI).trans (v.upper_mono (by rarith)), ?_⟩
  rw [v.spot_depth hp.box]
  rw [R_eq] at hr
  exact mul_le_mul_of_nonneg_left (by darith [hr]) zeta_pos.le

lemma kept_chamber (hp : L.Kept n p) (hr : 0 ≤ L.R n p) :
    L.dock n p ∈ L.chamber := by
  refine ⟨v.ref_nonneg hp.box, hr, ?_⟩
  have h₁ := v.upper_high (hp.depth_le.trans_lt (by darith)) (show 8 + 1 ≤ 16 by rarith)
  rw [low, v.dock_angle hp.box, dock_time]
  refine le_trans ?_ h₁.le
  have hb := hp.topR
  unfold tilted bar R cap at hb
  darith [hb]

lemma ample (hp : sp p ∈ box) (hs : 2 * r0 ≤ p 0)
    (hu : L.spot n p 0 ≤ L.high 2 (angle (L.spot n p))) : p ∈ L.K n := by
  have he : L.spot n p 0 ≤ L.a + L.D := by
    darith [hu, v.high_end (v.unit hp) (show 2 ≤ 100 by rarith)]
  have hd := v.tight hp hs he
  have top (a : ℝ) (ha : 3 ≤ a) : L.spot n p 0 + L.δ ≤ L.upper a (L.spot n p) := by
    refine le_trans ?_ ((v.high_mono ha).trans (v.high_upper (v.nonneg hp)))
    unfold high at hu ⊢
    darith [hu]
  have hr : L.R n p ≤ L.D := by rw [R_eq]; darith [he, v.ref_nonneg hp]
  have ht : L.η * L.R n p ≤ L.δ := (mul_le_mul_of_nonneg_left hr v.tilt.le).trans v.slack
  refine ⟨⟨hp, hs, hd.2.le, by darith [top 80 (by rarith), v.pos]⟩, ?_, ?_⟩
  · unfold bar cap
    darith [top 8 (by rarith), v.pos]
  · unfold tilted bar cap
    darith [top 8 (by rarith), ht]

/-! ### The seam -/

lemma seam_subset : L.w.seam 0 ⊆ L.bottom n := by
  rintro p ⟨hs, hx, hm⟩
  rw [add_zero] at hm
  have hu : rad (angle p) = 1 := rad_angle (by darith [hx.1, r0_pos])
  have hr : ret p ≤ L.a + L.D := by darith [hm, v.long _ hu, v.window.pos]
  rw [ret, div_le_iff₀ m_pos, hs] at hr
  have hp : sp p ∈ box := ⟨show 1.96 * r0 ≤ radius p by darith [hr, v.mhi, r0_pos], hx.2⟩
  refine ⟨v.ample hp hs.ge ?_, hs⟩
  by_cases h : radius p ≤ 3.2 * r0
  · obtain ⟨ht, he⟩ := v.leg hp h
    rw [← ht, ← he, high]; darith [hm, v.pos]
  · have hb : L.spot n p 0 ≤ L.b₀ - 1 := by
      apply le_of_mul_le_mul_left _ m_pos
      darith [lt_of_not_ge h, hs, (abs_lt.mp (v.flanged hp)).1, v.mlo, r0_pos]
    refine le_trans ?_ (v.early_high (v.unit hp) (by rarith))
    have ha := v.a_early
    unfold a at ha
    darith [ha, hb]

lemma bottom_T (hp : p ∈ L.bottom n) : L.T n p < 0 := by
  by_contra! he
  exact (v.beyond (kept hp.1).toRun he).2.2.ne hp.2.symm

end Voyage
end Plan

namespace Window
variable [Moment]

structure Cover (w : Window) (p : V 4) : Prop where
  time_lo : 1.95 * r0 < p 0
  time_hi : p 0 < 3.4 * r0
  lo : 1.9 * r0 < radius p
  hi : radius p ≤ π / 2
  before : ret p < w.hi (angle p) + w.gap

variable {w : Window} {p : V 4}

lemma Cover.mem (h : w.Cover p) : p ∈ w.strip :=
  ⟨⟨h.time_lo.le, h.time_hi.le⟩, ⟨h.lo.le, h.hi⟩, h.before.le⟩

end Window

namespace Plan.Voyage
variable [Moment] {L : Plan} {n : Nav} {p : V 4}
variable (v : L.Voyage n)
include v

lemma cover_of_small (hp : L.Run n p) (hr : radius p ≤ 3.2 * r0) :
    L.w.Cover p where
  time_lo := by darith [hp.enter, r0_pos]
  time_hi := by darith [hr, (v.room hp).2.2, r0_pos]
  lo := by darith [(v.inner hp).1, r0_pos]
  hi := hp.box.2
  before := by
    obtain ⟨ht, he⟩ := v.leg hp.box hr
    rw [ht, he]
    exact (v.high_run hp).trans_lt (v.high_gap (by rarith))

lemma ret_far (hp : p ∈ L.bottom n) (hr : 3 * r0 ≤ radius p) :
    ret p < L.w.early := by
  have hb : L.b₀ - 1 < L.w.early := by
    have h := v.a_early; unfold a at h; darith [h]
  rw [ret, hp.2, div_lt_iff₀ m_pos]

  darith [hr, r0_pos, v.mlo, mul_lt_mul_of_pos_right hb m_pos]

lemma bottom_cover (hmem : p ∈ L.bottom n) : L.w.Cover p := by
  have hp := (kept hmem.1).toRun
  obtain h|h := le_total (radius p) (3 * r0)
  · exact v.cover_of_small hp (by darith [h, r0_pos])
  refine ⟨by darith [hmem.2, r0_pos], by darith [hmem.2, r0_pos],
    by darith [h, r0_pos], hp.box.2, ?_⟩
  have ha := rad_angle (p := p) (by darith [h, r0_pos])
  darith [v.window.before _ ha, v.window.pos, v.ret_far hmem h]

lemma bottom_subset : L.bottom n ⊆ L.w.seam L.w.gap := by
  intro p hp
  exact ⟨hp.2, (v.bottom_cover hp).mem.2⟩

lemma early_shallow (hp : L.Early n p) (hd : depth (L.spot n p) < 0.34) :
    L.spot n p 0 < L.w.early - 1 := by
  have he := v.mono_b (hd.trans (show _ < 0.35 by darith))
  darith [he, hp.early, v.early]

lemma early_far (hp : L.Early n p) (hr : 3 * r0 ≤ radius p) :
    L.spot n p 0 < L.w.early - 1 := by
  have hd : depth (L.spot n p) < 0.34 := v.reg_inc.radius_anti.lt_iff_gt.mp
    (v.split.trans_le (hr.trans_eq (v.si hp.box).radius_eq))
  exact v.early_shallow hp hd

/-! ### Regularity and compactness -/

lemma cd_T (hp : sp p ∈ box) : ContDiffAt ℝ ∞ (L.T n) p :=
  (L.first.cd_T (v.si hp).pos).comp p (v.si hp).cd_locate

lemma cd_R (hp : sp p ∈ box) : ContDiffAt ℝ ∞ (L.R n) p := by
  have hc := L.last.cd_T (k := ∞) (v.dr hp).pos
  rw [funext L.last_T] at hc
  exact hc.comp p (v.dr hp).cd_locate

lemma cd_bar (hp : sp p ∈ box) : ContDiffAt ℝ 12 (L.bar n) p :=
  (v.cd_cap (v.si hp).pos).comp p ((v.si hp).cd_locate.of_le (by decide))

lemma cd_tilted (hp : sp p ∈ box) : ContDiffAt ℝ 12 (L.tilted n) p :=
  (v.cd_bar hp).add (contDiffAt_const.mul ((v.cd_R hp).of_le (by decide)))

lemma continuousOn_T : ContinuousOn (L.T n) (L.K n) :=
  fun _ hp => (v.cd_T (kept hp).box).continuousAt.continuousWithinAt

lemma continuousOn_R : ContinuousOn (L.R n) (L.K n) :=
  fun _ hp => (v.cd_R (kept hp).box).continuousAt.continuousWithinAt

lemma mem_iff : p ∈ L.K n ↔
    (((sp p ∈ box ∧ 2 * r0 ≤ p 0) ∧ depth (L.spot n p) ≤ 0.506) ∧ L.bar n p ≤ 0) ∧
      L.tilted n p ≤ 0 := by
  refine ⟨fun (hp : L.Kept n p) => ⟨⟨⟨⟨hp.box, hp.enter⟩, hp.depth_le⟩, hp.topI⟩, hp.topR⟩, ?_⟩

  rintro ⟨⟨⟨⟨hb, hs⟩, hd⟩, hi⟩, hr⟩
  exact ⟨⟨hb, hs, hd, (sub_nonpos.mp hi).trans (v.upper_mono (by rarith))⟩, hi, hr⟩

lemma closed : IsClosed (L.K n) := by
  change IsClosed {p | p ∈ L.K n}
  simp only [v.mem_iff]
  have hc : IsClosed {p : V 4 | sp p ∈ box ∧ 2 * r0 ≤ p 0} :=
    (isClosed_Icc.preimage continuous_radius).inter
      (isClosed_le continuous_const (continuous_apply _))
  have hd := hc.isClosed_le (f := fun p => depth (L.spot n p))
    (fun _ hp => (continuous_depth.continuousAt.comp (v.si hp.1).cd_locate.continuousAt)
      |>.continuousWithinAt)
    (continuousOn_const (c := (0.506 : ℝ)))
  have hi := hd.isClosed_le
    (fun _ hp => (v.cd_bar hp.1.1).continuousAt.continuousWithinAt)
    (continuousOn_const (c := 0))
  exact hi.isClosed_le (fun _ hp => (v.cd_tilted hp.1.1.1).continuousAt.continuousWithinAt)
    continuousOn_const

lemma compact : IsCompact (L.K n) := by
  refine (compact_rect (a := 2 * r0) (b := π) (c := -1) (d := π)).of_isClosed_subset
    v.closed ?_
  intro p hp
  have hr := v.room (kept hp).toRun
  have hd := one_add_depth p
  have hπ := Real.pi_pos
  exact ⟨⟨(kept hp).enter, by darith [hr.1, hr.2.2, hπ, v.wide]⟩,
    by darith [(Boost.box_range (kept hp).box).1, hd], by darith [hd, hr.1, hπ]⟩

lemma compact_bottom : IsCompact (L.bottom n) :=
  v.compact.inter_right (isClosed_eq (continuous_apply _) continuous_const)

lemma wet (hp : p ∈ L.K n) : 0 ≤ Canvas.factor 1 p :=
  (factor_nonneg (v.si (kept hp).box).range.2.le).mpr (kept hp).box.2

lemma near_mem (hp : p ∈ L.K n) :
    ∀ᶠ y in 𝓝 p, 0 ≤ Canvas.factor 1 y → 2 * r0 ≤ y 0 →
      L.bar n y ≤ 0 → L.tilted n y ≤ 0 → y ∈ L.K n := by
  obtain ⟨hl, hd⟩ := v.inner (kept hp).toRun
  have hi := v.si (kept hp).box
  have he := continuous_depth.continuousAt.comp hi.cd_locate.continuousAt
  filter_upwards [continuous_radius.continuousAt.eventually
      (Ioo_mem_nhds hl hi.range.2), he.eventually (gt_mem_nhds hd)]
    with y hy hy' hΩ hs h₁ h₂
  exact v.mem_iff.mpr
    ⟨⟨⟨⟨⟨hy.1.le, (factor_nonneg hy.2.le).mp hΩ⟩, hs⟩, le_of_lt hy'⟩, h₁⟩, h₂⟩

/-! ### Overlaps -/

lemma ledge_early (hp : sp p ∈ box) (ht : L.spot n p ∈ L.ledge) : L.Early n p := by
  have hb := v.bottom_le (v.nonneg hp)
  have hd := (v.ledge_bounds ht).shallow
  obtain ⟨h₁, h₂⟩ := abs_le.mp ht.2.1
  exact ⟨⟨hp, (v.enters hp (by darith [h₁, hb]) hd.le).le,
    by darith [hd], ht.2.2⟩, by darith [h₂]⟩

lemma sill_rise {t : V 4} (ht : t ∈ L.sill) : zoom t ∈ L.rise := by
  have he := v.sill_bounds ht
  have hf := Focus.of_nonneg ht.1
  have hz : 0 ≤ depth (zoom t) := by
    rw [hf.depth_zoom]
    exact mul_nonneg zeta_pos.le ht.1
  have hd : depth (zoom t) ≤ zeta * L.D := by
    rw [hf.depth_zoom]
    exact mul_le_mul_of_nonneg_left he.mem.2.2 zeta_pos.le
  obtain ⟨hl, hu⟩ := abs_le.mp ht.2.1
  unfold lateTime at hl hu
  rw [rise, mem_ofPred_eq, zoom_zero]
  refine ⟨⟨hz, by darith [hd, v.short]⟩,
    ((v.mono_b.monotone hd).trans v.shortB.le).trans ?_, ?_, ?_⟩
  · unfold a at hl; darith [hl, ht.1]
  · refine le_trans ?_ (v.high_upper hz)
    rw [hf.angle_zoom]
    exact he.high.le.trans (v.high_mono (by rarith))
  · rw [hf.depth_zoom]
    exact mul_le_mul_of_nonneg_left (by darith [hu]) zeta_pos.le

end Plan.Voyage

namespace Plan.Ok

lemma ledge_of_base [Moment] {L : Plan} {k : ℕ} (h : L.Ok k)
    {t : V 4} (ht : t ∈ L.rise) (hb : t 0 = L.b (depth t)) : t ∈ L.ledge := by
  refine ⟨ht.1, ?_, ht.2.2.1.trans (h.upper_mono (by rarith))⟩
  rw [hb, sub_self, abs_zero]
  exact zero_le_one

lemma segment [Moment] {L : Plan} {k : ℕ} (h : L.Ok k)
    {t : V 4} (hd : 0 ≤ depth t) (ht : zoom t ∈ L.rise) :
    ∃ z ∈ Icc (zeta * depth t) 0.506,
      t 0 = L.b (depth (label (t 0) z (angle t))) ∧
      ∀ x ∈ Icc (zeta * depth t) z, label (t 0) x (angle t) ∈ L.rise := by
  have hf := Focus.of_nonneg hd
  have hi := rad_angle hf.pos
  have hu := (h.rise_bounds ht).high
  rw [zoom_zero, hf.angle_zoom] at hu
  have hb : t 0 < L.b 0.45 := (hu.trans (h.high_gap (by rarith))).trans
    (by darith [h.late _ hi])
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc
    (h.rise_bounds ht).shallow.le L.continuous_b.continuousOn
    (show t 0 ∈ Icc _ _ from ⟨ht.2.1, hb.le⟩)
  rw [← hf.depth_zoom]
  refine ⟨z, ⟨hz.1, by darith [hz.2]⟩, ?_, ?_⟩
  · rw [depth_label (by darith [ht.1.1, hz.1]) hi, he]

  intro x hx
  have h₀ := ht.1.1.trans hx.1
  have hp : 0 < 1 + x := by darith [h₀]
  rw [rise, mem_ofPred_eq, label_zero, upper, depth_label hp hi, angle_label hp hi]
  refine ⟨⟨h₀, by darith [hx.2, hz.2]⟩, (h.mono_b.monotone hx.2).trans_eq he,
    ht.2.2.1.trans ?_, ht.2.2.2.trans hx.1⟩
  rw [upper, hf.angle_zoom]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 h.pos.le)

end Plan.Ok

namespace Plan.Ok
variable [Scene] [Sparse] {L : Plan} {k : ℕ} {n : Hy Nav}

lemma voyage (h : L.Ok k) (hn : Tame n) : Ev (L.Voyage n) := by
  have hp : 0 < (0.005 : ℝ) := by darith
  have hd : Near (𝓝 0) (zeta * L.D) := by
    simpa only [zero_mul] using near_zeta.mul (.const L.D)
  have hb : Near (𝓝 L.b₀) (L.b (zeta * L.D)) := by
    simpa only [b, mul_zero, add_zero] using
      hd.map L.continuous_b.continuousAt
  filter_upwards [hn.sound, ((Near.const 4).mul near_r0).ev_lt (.const (π/2))
    (by darith [Real.pi_pos]), hn.timing _ hp, tiny_mul_m (.const (L.b₀ - 1)) hp,
    tiny_mul_m (.const (L.a + L.D)) hp,
    h.radius_lt (x := 0.506) (c := 1.98) (by darith) (by darith),
    h.lt_radius (x := 0.45) (c := 2.1) (by darith) (by darith),
    h.radius_lt (x := 0.34) (c := 3) (by darith) (by darith),
    hb.ev_lt (.const (L.b₀ + 1)) (by darith), hd.ev_lt (.const 0.32) (by darith)]
    with i n₁ w g lo hi s a f r d using
    ⟨h.of_le (Nat.zero_le k), n₁, w, g, (abs_lt.mp lo).1, (abs_lt.mp hi).2, s, a, f, r, d⟩

variable (h : L.Ok k) (hn : Tame n) {t : Hy (V 4)} {z : V 4}
include h hn

lemma at_inc (ht : IncidentTag t z) :
    Ev (sp (L.inc.point n t) ∈ box ∧ L.spot n (L.inc.point n t) = t) := by
  filter_upwards [ht.bridge_inc h hn, ht.range_inc h] with i b hr
  rw [← b.radius_eq] at hr
  exact ⟨hr, b.locate_eq⟩

omit h in
lemma at_ref (L : Plan) (ht : ExteriorTag t z) :
    Ev (sp (L.ref.point n t) ∈ box ∧ L.dock n (L.ref.point n t) = t) := by
  filter_upwards [ht.bridge_ref L hn, ht.range_ref L] with i b hr
  rw [← b.radius_eq] at hr
  exact ⟨hr, b.locate_eq⟩

lemma layer_has (ht : ExteriorTag t z) (hu : Ev (t 0 ≤ L.high 2 (angle t))) :
    Ev (L.ref.point n t ∈ L.K n) := by
  filter_upwards [h.voyage hn, at_ref hn L ht, hu, ht.margin_ref L hn,
    ht.x_ref_lower L 3] with i v hb hu hm hl
  apply v.ample hb.1 (by darith [hl, (abs_lt.mp hm).1, r0_pos])
  rwa [← dock_time, ← v.dock_angle hb.1, hb.2]

lemma incident_has (hz : Near (𝓝 z) t)
    (hd : Ev (depth t ∈ Icc (zeta * L.D) (startX (t 0))))
    (hu : Ev (t 0 ≤ L.high 2 (angle t))) :
    IncidentTag t z ∧ Ev (L.inc.point n t ∈ L.K n ∧ L.R n (L.inc.point n t) ≤ 0) := by
  have h₁ : ExteriorTag t z :=
    ⟨hz, hd.mono fun s => (mul_pos zeta_pos h.D_pos).le.trans s.1⟩
  have ht : IncidentTag t z := by
    refine ⟨h₁, ?_⟩
    filter_upwards [hd, (L.near_startX h₁.near_time).ev_lt (.const 0.506) (by darith)]
      with i hx he using hx.2.trans he.le
  refine ⟨ht, ?_⟩
  filter_upwards [h.voyage hn, h.at_inc hn ht, hd, hu,
    tiny_mul_m ht.near_time (show 0 < 1 by rarith)]
    with i v hb hd hu hm
  let p := L.inc.point n t
  have hlo : 2 * r0 - m * t 0 ≤ radius p := by
    rw [(v.si hb.1).radius_eq, hb.2]
    have hc : 2 * r0 - m * t 0 ∈ Ioo 0 π := by
      rw [abs_lt] at hm
      exact ⟨by darith [hm.2, r0_pos], by darith [hm.1, v.wide, r0_pos]⟩
    exact (h.reg_inc.radius_depth hc).symm.le.trans
      (h.reg_inc.radius_anti.antitone hd.2)
  have he : 2 * r0 ≤ p 0 := by
    by_cases hle : radius p ≤ 3.2 * r0
    · have hr := (v.leg hb.1 hle).1
      rw [hb.2, ret, div_eq_iff m_pos.ne'] at hr

      darith [hr, hlo]
    · have hr := (abs_lt.mp (v.flanged hb.1)).1
      rw [hb.2] at hr
      darith [lt_of_not_ge hle, hr, (abs_lt.mp hm).1, r0_pos]
  have hp := v.ample hb.1 he (by rwa [hb.2])
  have hx : L.D ≤ depth (L.dock n p) := by
    apply le_of_mul_le_mul_left _ zeta_pos
    rw [← v.spot_depth hb.1, hb.2]
    exact hd.1
  refine ⟨hp, ?_⟩
  rw [R_eq]
  darith [hx, v.end_bound (kept hp).toRun]

lemma ledge_early (ht : Ev (t ∈ L.ledge)) :
    Ev (L.Early n (L.inc.point n t)) := by
  obtain ⟨z, hz⟩ := h.ledge_tag ht
  filter_upwards [h.voyage hn, h.at_inc hn hz, ht] with i v hb hl using
    v.ledge_early hb.1 (by rwa [hb.2])

end Plan.Ok

/-! ## Supply -/

section
variable [Moment]

lemma continuous_ret : Continuous ret :=
  ((continuous_apply _).sub continuous_radius).div_const _

lemma Window.Cover.near_mem {w : Window} {j : ℕ} {p : V 4}
    (h : w.Cover p) (hw : w.Ok j) :
    ∀ᶠ y in 𝓝 p, radius y ≤ π / 2 → y ∈ w.strip := by
  have hp : 0 < radius p := by darith [h.lo, r0_pos]
  have hc : ContinuousAt (fun y => w.hi (angle y) + w.gap) p :=
    ((hw.cd _ (rad_angle hp)).comp p (cd_angle hp)).continuousAt.add continuousAt_const
  filter_upwards [(continuous_apply _).continuousAt.eventually
      (Ioo_mem_nhds h.time_lo h.time_hi),
    continuous_radius.continuousAt.eventually (lt_mem_nhds h.lo),
    continuous_ret.continuousAt.eventually_lt hc h.before]
    with y ht hr hu hi using
      ⟨⟨ht.1.le, ht.2.le⟩, ⟨le_of_lt hr, hi⟩, hu.le⟩

/-- Metric for the early region, reading from the leg and comparator. -/
def supply (B g : Rep) (p : V 4) : Mat 4 4 :=
  if radius p < 3 * r0 then g p else B p

namespace Plan

def load (L : Plan) (n : Nav) (B g : Rep) := L.inc.boost n (supply B g)

structure Loaded (L : Plan) (k : ℕ∞ω) (n : Nav) (B g : Rep) : Prop extends L.Voyage n where
  order : 2 ≤ k
  top : k ≤ ∞
  trustB : ∀ p, Room p → Trust ∞ B p
  valid : ∀ p ∈ L.w.strip, Canvas.Valid 1 k g p
  agree : ∀ p ∈ L.w.strip, ret p ≤ L.w.early → g p = B p

variable {L : Plan} {k : ℕ∞ω} {n : Nav} {B g : Rep} {p : V 4}

lemma from_leg (hr : radius p < 3 * r0) : supply B g =ᶠ[𝓝 p] g := by
  filter_upwards [continuous_radius.continuousAt.eventually (gt_mem_nhds hr)] with y hy
    using ite_eq_left hy

namespace Loaded
variable (h : L.Loaded k n B g)
include h

lemma trust_leg (hp : L.w.Cover p) : Trust k g p := by
  refine ⟨hp.hi, ?_⟩
  filter_upwards [hp.near_mem h.window] with y hy hr using h.valid y (hy hr)

lemma trust_bottom (hp : p ∈ L.bottom n) : Trust k g p :=
  h.trust_leg (h.bottom_cover hp)

lemma from_B (hp : L.Early n p) (hu : L.spot n p 0 ≤ L.w.early - 1) :
    supply B g =ᶠ[𝓝 p] B := by
  obtain hr|hr := lt_or_ge (3 * r0) (radius p)
  · filter_upwards [continuous_radius.continuousAt.eventually (lt_mem_nhds hr)] with y hy
      using ite_eq_right (not_lt_of_ge (le_of_lt hy))
  have hs : radius p ≤ 3.2 * r0 := by darith [hr, r0_pos]
  have ht : ret p < L.w.early := by rw [(h.leg hp.box hs).1]; darith [hu]
  filter_upwards [(h.cover_of_small hp.toRun hs).near_mem h.window,
      continuous_ret.continuousAt.eventually (gt_mem_nhds ht)] with y hy he
  unfold supply
  split
  · rename_i hlo
    exact h.agree y (hy (by darith [h.wide, hlo, r0_pos])) (le_of_lt he)
  · rfl

lemma trust [Canvas.API] (hp : L.Early n p) : Trust k (supply B g) p := by
  obtain hr|hr := lt_or_ge (radius p) (3 * r0)
  · exact (h.trust_leg (h.cover_of_small hp.toRun (by darith [hr, r0_pos]))).congr (from_leg hr)
  · exact ((h.trustB p (h.room hp.toRun)).of_le h.order h.top).congr
      (h.from_B hp (h.early_far hp hr).le)

lemma base (hp : p ∈ L.bottom n) : Match (supply B g) g p := by
  obtain hr|hr := lt_or_ge (radius p) (3 * r0)
  · exact Match.of_germ (from_leg hr)
  · have hr' := (h.si (kept hp.1).box).range.2
    filter_upwards [(h.bottom_cover hp).near_mem h.window,
      continuous_radius.continuousAt.eventually (gt_mem_nhds hr'),
      continuous_ret.continuousAt.eventually (gt_mem_nhds (h.ret_far hp hr))]
      with y hy hr hu hΩ
    unfold supply
    split
    · rfl
    · exact (h.agree y (hy ((factor_nonneg (le_of_lt hr)).mp hΩ)) (le_of_lt hu)).symm

variable {t : V 4}

lemma from_back (hp : L.Early n p) (hb : L.inc.Bridge n t p) (hu : t 0 ≤ L.a + 8) :
    L.load n B g =ᶠ[𝓝 (L.inc.cast t)] L.inc.boost n B := by
  refine hb.boost_congr (h.from_B hp ?_)
  rw [spot, hb.locate_eq]
  darith [hu, h.a_early]

lemma origin (hp : L.Early n p) (hb : L.inc.Bridge n t p) :
    L.Origin n B g (L.load n B g) t := by
  have e : L.spot n p = t := hb.locate_eq
  subst t
  obtain hu|hu := le_or_gt (L.spot n p 0) (L.w.early - 1)
  · exact .inl ⟨hu, hb.boost_congr (h.from_B hp hu)⟩
  · have hd := le_of_not_gt (mt (h.early_shallow hp) (not_lt.mpr hu.le))
    have hr := lt_of_not_ge (mt (h.early_far hp) (not_lt.mpr hu.le))
    refine .inr ⟨hd, ?_, hb.boost_congr (from_leg hr)⟩
    rw [hb.point_eq]
    exact (h.cover_of_small hp.toRun (by darith [hr, r0_pos])).mem

end Loaded

lemma Origin.congr {t : V 4} {G H : Rep}
    (h : L.Origin n B g G t) (e : H =ᶠ[𝓝 (L.inc.cast t)] G) :
    L.Origin n B g H t := by
  rcases h with ⟨hu, hb⟩ | ⟨hd, hm, hg⟩
  · exact .inl ⟨hu, e.trans hb⟩
  · exact .inr ⟨hd, hm, e.trans hg⟩

end Plan
end

/-! ## Running both propagations -/

namespace Plan

section
variable [Scene]

structure Sailing (L : Plan) (s : Bool) (k j : ℕ) (n : Hy Nav) (B g : Hy Rep) : Prop where
  order : 30 ≤ k
  extra : 10^10 * k ≤ j
  ok : L.Ok j
  ahead : Ahead B
  survey : Surveyed L n B
  leg : LegEnd s j L.w B g

def packet (k : ℕ) := 100 * (1000 * k)

/-- After incoming solve through the overlap. -/
structure RisingSea (L : Plan) (s : Bool) (k j : ℕ) (n : Hy Nav) (B g G : Hy Rep) : Prop
    extends L.Sailing s k j n B g where
  rising : L.Rising s (packet k) (L.inc.boost n B) (L.load n B g) G

/-- After reflection. -/
structure Onward (L : Plan) (s : Bool) (k j : ℕ) (n : Hy Nav) (B g G H : Hy Rep) : Prop
    extends L.RisingSea s k j n B g G where
  reflected : L.Reflected s k (L.ref.boost n B) (L.amplify G) H

end

omit [Request] [Design] in
lemma packet_le (k : ℕ) : k ≤ packet k := by unfold packet; omega

variable [Scene] {L : Plan} {s : Bool} {k j : ℕ} {n : Hy Nav} {B g G : Hy Rep}
variable {t : Hy (V 4)} {z : V 4}

namespace Sailing
variable (h : L.Sailing s k j n B g)
include h

lemma tame : Tame n := h.survey.tame

lemma le_j : k ≤ j := by have := h.extra; omega

lemma two : 2 ≤ grade s k :=
  le_grade s ((by decide : 2 ≤ 30).trans h.order)

lemma regular : 2 ≤ grade s j :=
  h.two.trans (grade_mono _ h.le_j)

variable [Sparse]

lemma voyage : Ev (L.Voyage n) := h.ok.voyage h.tame

lemma loaded : Ev (L.Loaded (grade s j) n B g) := by
  filter_upwards [h.voyage, h.ahead.trust, h.leg.valid, h.leg.agree] with i v hb hv ha
    using ⟨v, h.regular, grade_le _ _, hb, hv, ha⟩

lemma high (ht : IncidentTag t z) (hp : Ev (L.Early n (L.inc.point n t))) :
    Ev (t 0 ≤ L.high 85 (angle t)) := by
  filter_upwards [h.voyage, hp, h.ok.at_inc h.tame ht] with i v hp e
  rw [← e.2]
  exact (v.high_run hp.toRun).trans (v.high_mono (by rarith))

lemma origin (ht : IncidentTag t z) (hp : Ev (L.Early n (L.inc.point n t))) :
    Ev (L.Origin n B g (L.load n B g) t) := by
  filter_upwards [h.loaded, hp, ht.bridge_inc h.ok h.tame] with i l hp b using l.origin hp b

variable [Canvas.API] [CurvatureAPI] [FluxAPI]

lemma tracks (ht : IncidentTag t z) (hp : Ev (L.Early n (L.inc.point n t))) :
    L.Tracks s (1000 * packet k) (L.inc.boost n B) (L.load n B g) t := by
  refine FluxAPI.init (by unfold packet; have := h.order; omega)
    (by unfold packet; have := h.extra; omega) h.ok h.ahead h.survey h.leg ht
    (h.high ht hp) ?_ (h.origin ht hp)
  filter_upwards [hp, h.loaded, ht.bridge_inc h.ok h.tame] with i hp l b using
    b.exact l.order l.top (l.trust hp).genuine

lemma incoming : L.Incoming s (1000 * packet k) (L.inc.boost n B) (L.load n B g) where
  tracks _ hp := by
    obtain ⟨z, ht⟩ := h.ok.ledge_tag hp
    exact h.tracks ht (h.ok.ledge_early h.tame hp)
  early := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro hp
    obtain ⟨z, ht⟩ := h.ok.ledge_tag hp
    filter_upwards [h.loaded, h.ok.ledge_early h.tame hp, ht.bridge_inc h.ok h.tame]
      with i l hp b using l.from_back hp b

lemma run_rising [RiseAPI] : ∃ G : Hy Rep, L.RisingSea s k j n B g G := by
  obtain ⟨G, hg⟩ := RiseAPI.run (h.order.trans (packet_le _))
    (h.ok.of_le (by unfold packet; have := h.extra; omega)) h.survey.inc h.incoming
  exact ⟨G, h, hg⟩

lemma axial (ht : ExteriorTag t z) (hp : Ev (L.Early n (L.inc.point n (zoom t))))
    (hr : Ev (L.lateTime t ≤ 1)) :
    Axial L s (100*k) n B g (L.load n B g) t (zeta * depth t) where
  through := by
    filter_upwards [ht.zoom_tag.upper, ht.focus] with i hu hf
    exact ⟨le_rfl, hf.depth_zoom.symm.trans_le hu⟩
  origin := h.origin ht.zoom_tag hp
  tracks x hx := by
    have he : Ev (label (t 0) x (angle t) = zoom t) := by
      filter_upwards [hx] with i hx
      rw [le_antisymm hx.2 hx.1]; rfl
    have hz : IncidentTag (label (t 0) x (angle t)) (rescale 0 z) := by
      refine ⟨⟨ht.zoom_tag.near.congr (he.mono fun e => e.symm), ?_⟩, ?_⟩
      · filter_upwards [he, ht.zoom_tag.nonneg] with i e hd; rwa [e]
      · filter_upwards [he, ht.zoom_tag.upper] with i e hd; rwa [e]
    refine (h.tracks hz ?_).of_le (by unfold packet; omega)
    filter_upwards [he, hp] with i e hp
    rwa [e]
  zero := by
    filter_upwards [h.loaded, hp, hr, ht.zoom_tag.bridge_inc h.ok h.tame] with i l hp hr b hd
    refine l.from_back hp b ?_
    rw [zoom_zero]
    rw [lateTime, hd] at hr
    darith [hr]

lemma shows (ht : ExteriorTag t z) (hp : Ev (L.Early n (L.inc.point n (zoom t))))
    (hr : Ev (L.lateTime t ≤ 1)) :
    L.Shows k (L.amplify (L.load n B g)) t z L.w.profile := by
  refine FluxAPI.weave h.order (by have := h.extra; omega) h.ok h.ahead h.survey h.leg
    ht ?_ hr (h.axial ht hp hr)
  filter_upwards [ht.focus, h.high ht.zoom_tag hp] with i hf hu
  rwa [zoom_zero, hf.angle_zoom] at hu

end Sailing

namespace RisingSea
variable [Sparse] (h : L.RisingSea s k j n B g G)
include h

lemma origin (ht : Ev (t ∈ L.rise)) (he : Ev (t 0 = L.b (depth t))) :
    Ev (L.Origin n B g G t) := by
  have hl : Ev (t ∈ L.ledge) := by
    filter_upwards [ht, he] with i using h.ok.ledge_of_base
  obtain ⟨z, hz⟩ := h.ok.ledge_tag hl
  filter_upwards [h.toSailing.origin hz (h.ok.ledge_early h.tame hl),
    h.rising.bottom, ht, he] with i ho hb ht he using ho.congr (hb _ ht he)

lemma axial (ht : ExteriorTag t z) (hp : Ev (zoom t ∈ L.rise)) :
    ∃ y : Hy ℝ, Axial L s (packet k) n B g G t y := by
  have he : Ev (∃ y ∈ Icc (zeta * depth t) 0.506,
      t 0 = L.b (depth (label (t 0) y (angle t))) ∧
      ∀ x ∈ Icc (zeta * depth t) y, label (t 0) x (angle t) ∈ L.rise) := by
    filter_upwards [ht.nonneg, hp] with i using h.ok.segment

  obtain ⟨y, hy⟩ := ev_exists.mp he
  have hm (x : Hy ℝ) (hx : Ev (x ∈ Icc (zeta * depth t) y)) :
      Ev (label (t 0) x (angle t) ∈ L.rise) := by
    filter_upwards [hy, hx] with i hy using hy.2.2 _
  refine ⟨y, hy.mono (fun hy => hy.1),
    h.origin (hm y (hy.mono fun hy => ⟨hy.1.1, le_rfl⟩)) (hy.mono fun hy => hy.2.1),
    fun x hx => h.rising.tracks _ (hm x hx), ?_⟩
  filter_upwards [hp, h.rising.early, ht.focus] with i hp he hf hd
  apply he _ hp
  have hr := hp.2.2.2
  rw [hf.depth_zoom, hd] at hr
  darith [le_of_mul_le_mul_left hr zeta_pos]

lemma shows [FluxAPI] (ht : ExteriorTag t z) (hp : Ev (zoom t ∈ L.rise))
    (hr : Ev (L.lateTime t ≤ 1)) :
    L.Shows (1000 * k) (L.amplify G) t z L.w.profile := by
  obtain ⟨y, hy⟩ := h.axial ht hp
  refine FluxAPI.weave (by have := h.order; omega) (by have := h.extra; omega)
    h.ok h.ahead h.survey h.leg ht ?_ hr hy
  filter_upwards [ht.focus, hp] with i hf hp
  have hu := (h.ok.rise_bounds hp).high.le
  rwa [zoom_zero, hf.angle_zoom] at hu

lemma sill_rise (hp : Ev (t ∈ L.sill)) : Ev (zoom t ∈ L.rise) := by
  filter_upwards [h.voyage, hp] with i v using v.sill_rise

lemma prepared [CurvatureAPI] [FluxAPI] :
    L.Prepared s (1000*k) (L.ref.boost n B) (L.amplify G) where
  sound := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro hp
    obtain ⟨z, ht⟩ := h.ok.sill_tag hp
    have ht' := (h.rising.tracks _ (h.sill_rise hp)).of_le
      (show 1000 * k ≤ _ by unfold packet; omega)
    filter_upwards [ht.switch h.ok, ht'.sound] with i hs using
      hs.exact (h.two.trans (grade_mono _ (by omega))) (grade_le _ _)
  shows _ _ hz hp := by
    refine h.shows ⟨hz, hp.mono fun hp => hp.1⟩ (h.sill_rise hp) ?_
    filter_upwards [hp] with i hp using
      (abs_le.mp hp.2.1).2.trans (by rarith)
  early := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro hp
    obtain ⟨z, ht⟩ := h.ok.sill_tag hp
    filter_upwards [h.sill_rise hp, h.rising.early, ht.switch h.ok,
      ht.zoom_tag.bridge_inc h.ok h.tame] with i hp he hs b hu
    exact (hs.amplify_to_ref b (he _ hp (by rw [zoom_zero]; darith [hu])).symm).symm

lemma run_onward [CurvatureAPI] [FluxAPI] [ReflectAPI] :
    ∃ H : Hy Rep, L.Onward s k j n B g G H := by
  obtain ⟨H, hr⟩ := ReflectAPI.run h.order (h.ok.of_le (by have := h.extra; omega))
    h.survey.ref h.prepared
  exact ⟨H, h, hr⟩

end RisingSea

end Plan

/-! ## Pasting -/

namespace Plan

section
variable [Moment]

def rear (L : Plan) (n : Nav) := {p ∈ L.K n | L.T n p ≤ 0}
def left (L : Plan) (n : Nav) := {p ∈ L.K n | L.R n p ≤ 0}
def mid (L : Plan) (n : Nav) := {p ∈ L.left n | 0 ≤ L.T n p}
def right (L : Plan) (n : Nav) := {p ∈ L.K n | 0 ≤ L.R n p}

variable {L : Plan} {n : Nav} {p : V 4}

lemma K_cases (hp : p ∈ L.K n) : p ∈ L.left n ∪ L.right n :=
  (le_total _ _).imp (fun hr => ⟨hp, hr⟩) (fun hr => ⟨hp, hr⟩)

lemma left_cases (hp : p ∈ L.left n) : p ∈ L.rear n ∪ L.mid n :=
  (le_total _ _).imp (fun ht => ⟨hp.1, ht⟩) (fun ht => ⟨hp, ht⟩)

namespace Voyage
variable (v : L.Voyage n)
include v

lemma rear_early (hp : p ∈ L.rear n) : L.Early n p :=
  v.early_of_T (kept hp.1).toRun hp.2

lemma rear_left : L.rear n ⊆ L.left n :=
  fun _ hp => ⟨hp.1, (v.R_neg (kept hp.1).toRun hp.2).le⟩

lemma mid_rise (hp : p ∈ L.mid n) : L.spot n p ∈ L.rise :=
  v.kept_rise (kept hp.1.1) hp.2 hp.1.2

lemma right_chamber (hp : p ∈ L.right n) : L.dock n p ∈ L.chamber :=
  v.kept_chamber (kept hp.1) hp.2

lemma overlap (hp : p ∈ L.left n ∩ L.right n) : p ∈ L.mid n :=
  ⟨hp.1, (v.T_before_R (kept hp.1.1).toRun hp.2.2).le⟩

lemma closed_rear : IsClosed (L.rear n) :=
  v.closed.isClosed_le v.continuousOn_T continuousOn_const
lemma closed_left : IsClosed (L.left n) :=
  v.closed.isClosed_le v.continuousOn_R continuousOn_const
lemma closed_mid : IsClosed (L.mid n) :=
  v.closed_left.isClosed_le continuousOn_const (v.continuousOn_T.mono (fun _ hp => hp.1))
lemma closed_right : IsClosed (L.right n) :=
  v.closed.isClosed_le continuousOn_const v.continuousOn_R
lemma compact_left : IsCompact (L.left n) :=
  v.compact.of_isClosed_subset v.closed_left (fun _ hp => hp.1)

end Voyage

structure Stock (L : Plan) (k : ℕ∞ω) (n : Nav) (B g G H : Rep) : Prop
    extends L.Loaded k n B g where
  ni : ∀ p ∈ L.mid n, L.inc.Bridge n (L.spot n p) p
  nr : ∀ p ∈ L.right n, L.ref.Bridge n (L.dock n p) p
  incoming : ∀ t ∈ L.rise, L.inc.Exact k G t
  pick : ∀ t ∈ L.rise, t 0 = L.b (depth t) → G =ᶠ[𝓝 (L.inc.cast t)] L.load n B g
  back : ∀ t ∈ L.rise, t 0 ≤ L.a + 2 → G =ᶠ[𝓝 (L.inc.cast t)] L.inc.boost n B
  returned : ∀ t ∈ L.chamber, L.ref.Exact k H t
  meets : ∀ t ∈ L.chamber, L.lateTime t = 0 → L.ref.Same H (L.amplify G) t
  traces : ∀ t ∈ L.chamber, L.ref.Traces H (L.ref.boost n B) t

structure Packed (L : Plan) (k : ℕ∞ω) (n : Nav) (B g G H F : Rep) : Prop where
  coast : ∀ p ∈ L.K n, Coast k F p
  rear : ∀ p ∈ L.rear n, F =ᶠ[𝓝 p] supply B g
  mid : ∀ p ∈ L.mid n, L.inc.boost n F =ᶠ[𝓝 (L.inc.cast (L.spot n p))] G
  right : ∀ p ∈ L.right n, L.ref.Same (L.ref.boost n F) H (L.dock n p)

namespace Stock
variable {k : ℕ∞ω} {B g G H : Rep} (h : L.Stock k n B g G H)
include h

lemma overlap (hp : p ∈ L.rear n ∩ L.mid n) :
    supply B g =ᶠ[𝓝 p] L.inc.restore n G :=
  (h.ni _ hp.2).boost_germ_iff.mp (h.pick _ (h.mid_rise hp.2)
    (h.first_zero.mp (hp.1.2.antisymm hp.2.2))).symm

lemma meet (hp : p ∈ L.left n ∩ L.right n) :
    Match (L.inc.restore n G) (L.ref.restore n H) p := by
  have hm := h.toVoyage.overlap hp
  have hr := h.nr _ hp.2
  have hi : L.inc.Bridge n (zoom (L.dock n p)) p := by
    rw [h.zoom_spot (kept hp.1.1).box]; exact h.ni _ hm
  have hs : L.Switch (L.dock n p) :=
    ⟨h.focus (kept hp.1.1).box, hi.source, hr.source⟩
  have he := h.meets _ (h.right_chamber hp.2) (hp.1.2.antisymm hp.2.2)
  have ha := hs.amplify_to_ref hi (hi.near_boost_restore G)

  refine hr.boost_same_iff.mp ?_
  filter_upwards [he, ha] with q he ha hw using ha.trans (he hw).symm

variable [CurvatureAPI]

lemma coast_mid (hp : p ∈ L.mid n) : Coast k (L.inc.restore n G) p := by
  have hk := kept hp.1.1
  have hi := h.ni _ hp
  obtain hl|he := (show radius p ≤ π / 2 from hk.box.2).lt_or_eq
  · exact Coast.interior (hi.genuine h.order h.top (h.incoming _ (h.mid_rise hp))) hl
  · have hd : depth (L.spot n p) = 0 := by
      apply h.reg_inc.radius_anti.injective
      rw [Boost.radius_zero]
      exact hi.radius_eq.symm.trans he
    have hu := (h.mid_rise hp).2.2.2
    rw [hd, ← mul_zero zeta] at hu
    have hb := h.back _ (h.mid_rise hp) (by darith [le_of_mul_le_mul_left hu zeta_pos])
    exact ((h.trustB _ (h.room hk.toRun)).coast.of_le h.top).congr
      (hi.boost_germ_iff.mp hb.symm).symm

lemma coast_right (hp : p ∈ L.right n) : Coast k (L.ref.restore n H) p :=
  (h.nr _ hp).coast h.order h.top (h.returned _ (h.right_chamber hp))
    (h.trustB _ (h.room (kept hp.1).toRun)) (h.traces _ (h.right_chamber hp))

lemma pack [Canvas.API] : ∃ F, L.Packed k n B g G H F := by
  obtain ⟨f, rear, mid⟩ := paste_germs h.closed_rear h.closed_mid (fun _ => h.overlap)
  have hf : ∀ p ∈ L.left n, Coast k f p := by
    intro p hp
    rcases left_cases hp with hl|hm
    · exact (h.trust (h.rear_early hl)).coast.congr (rear _ hl)
    · exact (h.coast_mid hm).congr (mid _ hm)
  obtain ⟨F, hl, hr, hc⟩ := paste_coast h.top h.closed_left h.closed_right hf
    (fun _ => h.coast_right) (fun _ hp => h.wet hp.1) fun _ hp =>
      (Match.of_germ (mid _ (h.toVoyage.overlap hp))).trans (h.meet hp)
  exact ⟨F, fun _ hp => hc _ (K_cases hp),
    fun _ hp => (hl _ (h.rear_left hp)).trans (rear _ hp),
    fun _ hp => (h.ni _ hp).boost_germ_iff.mpr ((hl _ hp.1).trans (mid _ hp)),
    fun _ hp => (h.nr _ hp).boost_same_iff.mpr (hr _ hp)⟩

end Stock

lemma Loaded.of_le {i j : ℕ∞ω} {B g : Rep} (h : L.Loaded j n B g) (hi : 2 ≤ i)
    (hj : i ≤ j) : L.Loaded i n B g :=
  { h with order := hi
           top := hj.trans h.top
           valid := fun _ hp => (h.valid _ hp).of_le hi hj }

end

variable [Scene] [Sparse]
variable {L : Plan} {s : Bool} {k j : ℕ} {n : Hy Nav} {B g G H : Hy Rep} {p : Hy (V 4)}

namespace Ok
variable (h : L.Ok j) (hn : Tame n)
include h hn

lemma mid_tag (hp : Ev (p ∈ L.mid n)) : ∃ z, IncidentTag (L.spot n p) z := by
  apply h.rise_tag
  filter_upwards [h.voyage hn, hp] with i v using v.mid_rise

lemma right_tag (hp : Ev (p ∈ L.right n)) : ∃ z, ExteriorTag (L.dock n p) z := by
  apply h.chamber_tag
  filter_upwards [h.voyage hn, hp] with i v using v.right_chamber

lemma ni : Ev (∀ p ∈ L.mid n, L.inc.Bridge n (L.spot n p) p) := by
  rw [ev_forall]; intro p; rw [ev_imp]; intro hp
  obtain ⟨z, ht⟩ := h.mid_tag hn hp
  filter_upwards [hp, h.voyage hn, ht.source_inc h] with i hp v hs using
    ⟨v.si (kept hp.1.1).box, hs⟩

lemma nr : Ev (∀ p ∈ L.right n, L.ref.Bridge n (L.dock n p) p) := by
  rw [ev_forall]; intro p; rw [ev_imp]; intro hp
  obtain ⟨z, ht⟩ := h.right_tag hn hp
  filter_upwards [hp, h.voyage hn, ht.source_ref L] with i hp v hs using
    ⟨v.dr (kept hp.1).box, hs⟩

end Ok

namespace Onward
variable (h : L.Onward s k j n B g G H)
include h

lemma stock : Ev (L.Stock (grade s k) n B g G H) := by
  have hin : Ev (∀ t ∈ L.rise, L.inc.Exact (grade s k) G t) := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro ht
    exact ((h.rising.tracks _ ht).of_le (packet_le _)).sound
  filter_upwards [h.loaded, h.ok.ni h.tame, h.ok.nr h.tame, hin, h.rising.bottom,
      h.rising.early, h.reflected.sound, h.reflected.bottom, h.reflected.traces]
    with i l ni nr inn pick back ret meet tr using
      ⟨l.of_le h.two (grade_mono _ h.le_j), ni, nr, inn, pick, back, ret, meet, tr⟩

lemma pack [Canvas.API] [CurvatureAPI] :
    ∃ F : Hy Rep, Ev (L.Packed (grade s k) n B g G H F) :=
  ev_exists.mp (h.stock.mono fun hr => hr.pack)

variable {F : Hy Rep} {t : Hy (V 4)} {z : V 4} (hf : Ev (L.Packed (grade s k) n B g G H F))
include hf

lemma incident [Canvas.API] [CurvatureAPI] [FluxAPI] (ht : IncidentTag t z)
    (hp : Ev (L.inc.point n t ∈ L.left n)) :
    NearJet k (L.inc.atTag (L.inc.boost n F)) (fun _ => eta 4) t z := by
  have x := h.survey.inc.metric
  have b := ht.bridge_inc h.ok h.tame
  obtain hp|hp := ev_or.mp (hp.mono (fun hp => left_cases hp))
  · have he : Ev (L.Early n (L.inc.point n t)) := by
      filter_upwards [h.voyage, hp] with i v using v.rear_early
    apply (((h.tracks ht he).near x ht).of_le (by unfold packet; omega)).congr _ .rfl
    filter_upwards [hp, hf, b] with i hp f b using
      b.tag_arrow.tends.eventually (b.boost_congr (f.rear _ hp).symm)
  · have hr : Ev (t ∈ L.rise) := by
      filter_upwards [h.voyage, hp, h.ok.at_inc h.tame ht] with i v hp e
      rw [← e.2]; exact v.mid_rise hp
    apply (((h.rising.tracks _ hr).near x ht).of_le (packet_le _)).congr _ .rfl
    filter_upwards [hp, hf, b, h.ok.at_inc h.tame ht] with i hp f b e
    have he := f.mid _ hp
    rw [e.2] at he
    exact b.tag_arrow.tends.eventually he.symm

lemma shows_left [Canvas.API] [CurvatureAPI] [FluxAPI] (ht : ExteriorTag t z)
    (hp : Ev (L.ref.point n t ∈ L.left n)) :
    L.Shows k (L.ref.boost n F) t z L.w.profile := by
  have b := ht.zoom_tag.bridge_inc h.ok h.tame
  have a := h.ok.at_inc h.tame ht.zoom_tag
  have c := ht.switch h.ok
  have hr : Ev (L.lateTime t ≤ 1) := by
    filter_upwards [hp, Ok.at_ref h.tame L ht] with i hp e
    rw [← e.2]
    exact hp.2.trans zero_le_one
  have hl : Ev (L.inc.point n (zoom t) ∈ L.left n) := by
    filter_upwards [hp, ht.focus] with i hp hf
    rwa [hf.point_zoom]
  obtain he|he := ev_or.mp (hl.mono (fun hl => left_cases hl))
  · have he' : Ev (L.Early n (L.inc.point n (zoom t))) := by
      filter_upwards [h.voyage, he] with i v using v.rear_early
    apply (h.toSailing.shows ht he' hr).congr ht
    filter_upwards [he, hf, b, c] with i he f b c using
      c.amplify_to_ref b (b.boost_congr (f.rear _ he))
  · have hr' : Ev (zoom t ∈ L.rise) := by
      filter_upwards [h.voyage, he, a] with i v he a
      rw [← a.2]
      exact v.mid_rise he
    apply ((h.shows ht hr' hr).of_le (by omega)).congr ht
    filter_upwards [he, hf, b, c, a] with i he f b c a
    have e := f.mid _ he
    rw [a.2] at e
    exact c.amplify_to_ref b e

lemma shows_right [CurvatureAPI] (ht : ExteriorTag t z)
    (hp : Ev (L.ref.point n t ∈ L.right n)) :
    L.Shows k (L.ref.boost n F) t z L.w.profile := by
  have a := Ok.at_ref h.tame L ht
  have hc : Ev (t ∈ L.chamber) := by
    filter_upwards [h.voyage, hp, a] with i v hp a
    rw [← a.2]
    exact v.right_chamber hp
  apply (h.reflected.shows _ _ ht.near hc).of_same ht
  · filter_upwards [hp, hf, a] with i hp f a
    rw [← a.2]
    exact f.right _ hp
  · filter_upwards [hp, hf, ht.bridge_ref L h.tame] with i hp f b
    exact (Sound.cd (b.exact h.two (grade_le _ _) (f.coast _ hp.1).toSound)).of_le
      (le_grade _ le_rfl)

lemma cargo [Canvas.API] [CurvatureAPI] [FluxAPI] : Cargo L s k n g F where
  coast := hf.mono fun f => f.coast
  trust := by
    filter_upwards [hf, h.stock] with i f l p hp ht using
      (l.trust (l.rear_early ⟨hp, ht⟩)).congr (f.rear _ ⟨hp, ht⟩)
  base := by
    filter_upwards [hf, h.stock] with i f l p hp using
      (Match.of_germ (f.rear _ ⟨hp.1, (l.bottom_T hp).le⟩)).trans (l.base hp)
  incident _ _ ht hp hr := h.incident hf ht (hp.and hr)
  layer _ _ ht hp := by
    obtain hp|hp := ev_or.mp (hp.mono fun hp => K_cases hp)
    · exact h.shows_left hf ht hp
    · exact h.shows_right hf ht hp

end Onward
end Plan

theorem makeCargo [Scene] [Sparse] [Canvas.API] [CurvatureAPI]
    [FluxAPI] [RiseAPI] [ReflectAPI] : CargoAPI where
  make {L s k j n B g} hk hj ho hb hn hg := by
    have h : L.Sailing s k j n B g := ⟨hk, hj, ho, hb, hn, hg⟩
    obtain ⟨G, hr⟩ := h.run_rising
    obtain ⟨H, h'⟩ := hr.run_onward
    obtain ⟨F, hf⟩ := h'.pack
    exact ⟨F, h'.cargo hf⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.makeCargo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
