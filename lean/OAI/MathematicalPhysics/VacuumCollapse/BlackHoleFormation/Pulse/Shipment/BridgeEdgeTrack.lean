module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgePatch
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.GeometryAPI

/-!
# Propagation of the edge through the pulse
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Ferry geometry from the tank

Along the propagated edge the `height` graph of the boundary is
exactly the tracked depth. Fit that graph into the two-chart
picture. The graph extension at large v is auxiliary: in that
range of the early slab one is far from this boundary.
-/

section
open Kerr Ferry AP AP.Scri Handoff Edge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable (s : Shipment) (p : Param)

abbrev post := Icc s.t.a s.Z

abbrev bow (n : V 3) := Slice.time ((s.slice p).edge n)

def arc (n : V 3) := path (s.slice p).track ((s.slice p).address n)

def height (v : ℝ) := ((s.slice p).track (min v s.Z)).depth

def wake (z : V 4) := s.height p (z 0) (ang z) - x z

def course (n : V 3) (t : ℝ) := s.t.a + (s.bow p n - s.t.a) * t

def sail (n : V 3) := s.arc p n ∘ s.course p n

/-- The Ferry, given the spliced metric on the F side and
a curvature bound. -/
def ship (h : Lor (flat 4)) (k : ℝ) : Ferry where
  hP := s.pp p h
  hF := s.ff p h
  R := s.R
  toF := radInv s.spin
  toP := radial s.spin
  v0 := s.t.a
  height := s.height p
  f := (s.slice p).edge
  addr := (s.slice p).address
  label := tag (s.slice p).track
  ray := s.sail p
  Kmax := k

structure Trim : Prop extends
    Geometry s.t.a s.Z s.tol s.t.W s.e.edge s.slice (s.inside p) p where
  gs : s.Good
  param : p ∈ params

variable {s p} {v r : ℝ} {n : V 3} {z : V 4}

lemma Good.trim [GeometryAPI] (gs : s.Good) (hp : p ∈ params) : s.Trim p := by
  obtain ⟨_, c, -⟩ := gs.embarks
  exact ⟨GeometryAPI.geometry (by decide) (le_trans (by norm_num) gs.big.le) gs.runs
    (fun _ hn => ⟨(c.cargo.bound hn).1, (c.cargo.edge hn).of_le (by decide)⟩)
    gs.rides hp, gs, hp⟩

lemma height_eq (hv : v ≤ s.Z) : s.height p v = ((s.slice p).track v).depth := by
  rw [height, min_eq_left hv]

lemma wake_eq (hv : z 0 ≤ s.Z) : s.wake p z = Edge.lag (s.slice p).track z := by
  rw [wake, height_eq hv]; rfl

lemma convene (hr : 0.4 ≤ r) : vShift r = Slice.time r :=
  vShift_hi (le_trans (by norm_num) hr)

lemma radial_time_band (hx : x z ∈ Slice.band) (ht : z 0 = 0) :
    radial s.spin z 0 = Slice.time (x z) := by
  rw [radial_time, ht, zero_add, convene hx.1]

lemma ahead (hz : z ∈ strip) : z 0 < radial s.spin z 0 :=
  lt_add_of_pos_right _ (lt_trans (by norm_num) (shift_min hz))

lemma Good.time_window (gs : s.Good) (hr : r ∈ Slice.band) :
    Slice.time r ∈ Ioo s.t.a s.Z := by
  have hb := Slice.time_mem hr
  exact ⟨lt_of_lt_of_le (gs.neg.trans (by norm_num)) hb.1,
    hb.2.trans_lt (lt_trans (by norm_num) gs.big)⟩

lemma Good.meeting (gs : s.Good) (hx : x z ∈ Slice.band) (ht : z 0 = 0) :
    s.wake p (radial s.spin z) = - (s.slice p).gap (x z) (ang z) := by
  have h := hx.2.trans_lt six_two
  rw [wake, x_radial _ h, ang_radial _ h, radial_time_band hx ht,
    height_eq (gs.time_window hx).2.le, Slice.gap, neg_sub]
  rfl

namespace Trim
variable (tr : s.Trim p)
include tr

lemma wide (hv : s.t.a ≤ v) (n) : s.height p v n ∈ Ioo 0.4 0.6 :=
  (tr.depth ⟨le_min hv tr.gs.aZ.le, min_le_right ..⟩ n).1

lemma room (hv : v ∈ s.post) (n) : s.height p v n < s.t.W v := by
  rw [height_eq hv.2]
  exact (tr.depth hv n).2

lemma first (hn : rad n = 1) : s.height p s.t.a n = s.e.edge n := by
  rw [height_eq tr.gs.aZ.le]
  exact (tr.initial hn).1

lemma height_cont (hv : s.t.a ≤ v) (hn : rad n = 1) :
    ContinuousAt (fun y : Param × ℝ × V 3 => s.height y.1 y.2.1 y.2.2) (p, v, n) := by
  unfold height
  have c : ContinuousAt (fun y : Param × ℝ × V 3 => (y.1, min y.2.1 s.Z, y.2.2)) (p, v, n) :=
    continuousAt_fst.prodMk
      ((continuousAt_snd.fst.min continuousAt_const).prodMk_nhds continuousAt_snd.snd)
  have d := tr.depth_cd ⟨le_min hv tr.gs.aZ.le, min_le_right ..⟩ hn
  have h := d.continuousAt.comp_of_eq c rfl
  exact h

lemma band (n) : (s.slice p).edge n ∈ Ioo 0.4 0.6 :=
  (tr.good.across.bounds n).1

lemma wind (n) : s.bow p n ∈ Ioo s.t.a s.Z :=
  tr.gs.time_window (tr.good.across.edge_mem n)

lemma profile (hz : z ∈ strip) (ht : z 0 = 0) :
    (0 ≤ s.wake p (radial s.spin z) ↔ x z ≤ (s.slice p).edge (ang z)) ∧
    (s.wake p (radial s.spin z) = 0 ↔ x z = (s.slice p).edge (ang z)) := by
  rcases lt_or_ge (x z) 0.4 with hx | hx
  · have a := hx.trans (tr.band (ang z)).1
    have hv : s.t.a < radial s.spin z 0 := tr.gs.neg.trans (ht ▸ ahead (s := s) hz)
    have b : 0 < s.wake p (radial s.spin z) :=
      sub_pos.mpr ((x_radial _ (thin hz)).trans_lt (hx.trans (tr.wide hv.le _).1))
    exact ⟨iff_of_true b.le a.le, iff_of_false b.ne' a.ne⟩
  · have hr : x z ∈ Slice.band := ⟨hx, hz.2.le⟩
    have hn := rad_ang (thin hz)
    rw [tr.gs.meeting hr ht, neg_nonneg, neg_eq_zero]
    exact ⟨(tr.good.across.le_edge hr hn).symm, (tr.good.across.eq_edge hr hn).symm⟩

lemma edge (n) : (s.slice p).edge n ∈ Ioo 0 wallX := by
  refine ⟨lt_trans (by norm_num) (tr.band n).1, ?_⟩
  have h := (abs_lt.mp (tr.good.across.bounds n).2).2.trans_le tr.gs.tolerance
  unfold wallX
  linarith only [h]

variable {h : Lor (flat 4)} {k : ℝ}
local notation "b" => s.ship p h k

lemma wake_cont (hv : s.t.a ≤ z 0) (hx : x z < 2) : ContinuousAt (s.wake p) z := by
  have c : ContinuousAt (fun z : V 4 => (p, z 0, ang z)) z :=
    continuousAt_const.prodMk (cont_time.continuousAt.prodMk
      (contDiffAt_ang (k := 0) hx).continuousAt)
  have d := (tr.height_cont hv (rad_ang hx)).comp_of_eq c rfl
  exact d.sub continuous_x.continuousAt

lemma basin : (b).Basin where
  toF_cd hz := contDiffAt_radInv _ ⟨hz.1, thin hz⟩
  toP_cd hz := contDiffAt_radial _ ⟨hz.1, thin hz⟩
  toF_x hz := x_radInv _ (thin hz)
  toP_x hz := x_radial _ (thin hz)
  toP_toF hz := radial_radInv _ (thin hz)
  toF_toP hz := radInv_radial _ (thin hz)
  start := tr.gs.neg
  lag := tr.wake_cont
  wide hv _ := tr.wide hv _
  edge _ := tr.edge _
  profile := tr.profile
  advanced := ahead (s := s)
  retarded_lim := early_lim
  advanced_lim := late_lim

lemma ch_v (hz : z ∈ (b).ch) : z 0 ≤ 5.2*s.A := by
  have hx := tr.basin.ch_deep hz
  have ht : z 0 - vShift (x z) ≤ 0 := earlyP_t hz.1 (tr.basin.ch_strip hz)
  rw [convene hx.le, Slice.time] at ht
  linarith only [ht, hx, tr.gs.size]

lemma ch_half (hz : z ∈ (b).ch) : z 0 ∈ Ico s.t.a s.Z :=
  ⟨hz.1.1, (tr.ch_v hz).trans_lt (by unfold Z; linarith only [tr.gs.size])⟩

lemma ch_cold (hz : z ∈ (b).ch) : z ∈ cold s.A :=
  have hx := tr.basin.ch_strip hz
  cold_strip tr.gs.size hx (tr.ch_v hz) (earlyP_t hz.1 hx)

lemma ch_metric (hz : z ∈ (b).ch) : (b).hP.mat z = s.inside p z :=
  (congrArg Cone.g (s.pp_cold p h (tr.ch_cold hz))).trans (skin_eq hz.1.1)

end Trim

end

/-!
## Cutting the edge at the through seam

The generators form a foliation labelled by the initial angles.
Re-index them by the end angles, without changing their direction.
Truncate at their intersection with the time-zero slice in F. We
verify this intersection is unique and that each generator
runs strictly below the slice until meeting it; this uses the
regularity and bijectivity of the address map from the pulse tank,
and does not require temporal properties of the seam.
-/

section
open Kerr Ferry AP AP.Scri Handoff Edge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {n : V 3} {t v : ℝ} {h : Lor (flat 4)} {k : ℝ}
local notation "b" => s.ship p h k

lemma arc_v : s.arc p n v 0 = v := rfl

namespace Trim
variable (tr : s.Trim p)
include tr

lemma at_angle (hv : v ∈ s.post) {m} (hm : rad m = 1)
    (he : ((s.slice p).track v).label m = (s.slice p).address n) :
    s.arc p n v = polar v (s.height p v m) m := by
  rw [height_eq hv.2, arc, ← he, path, Front.event,
    (tr.regular hv).fst_label hm]
  rfl

lemma follow (n) (hv : v ∈ s.post) :
    let z := s.arc p n v
    x z ∈ Ioo 0.4 0.6 ∧ s.wake p z = 0 ∧
      tag (s.slice p).track z = (s.slice p).address n := by
  let m := (((s.slice p).track v) ((s.slice p).address n)).1
  have hm : rad m = 1 := (tr.regular hv).sphere _
  have he := (tr.regular hv).label_eq (tr.good.rad_address n)
  have hw := tr.wide hv.1 m
  have hx := hw.2.trans six_two
  dsimp only
  rw [wake, tag, arc_v, tr.at_angle hv hm he, x_polar _ hx hm, ang_polar _ hx hm]
  exact ⟨hw, sub_self _, he⟩

lemma arc_strip (n) (hv : v ∈ s.post) : s.arc p n v ∈ strip :=
  Ioo_subset_Ioo_left (by norm_num) (tr.follow n hv).1

lemma same_arc {m w} (hn : rad n = 1) (hm : rad m = 1) (hv : v ∈ s.post)
    (e : s.arc p n v = s.arc p m w) : n = m ∧ v = w := by
  obtain rfl : v = w := congrArg (fun z => z 0) e
  refine ⟨tr.good.bijOn.injOn hn hm ?_, rfl⟩
  rw [← (tr.follow n hv).2.2, ← (tr.follow m hv).2.2, e]

lemma on_arc (hz : z ∈ (b).ch) : ∃ n ∈ nr, s.arc p n (z 0) = z := by
  have hv := Ico_subset_Icc_self (tr.ch_half hz)
  obtain ⟨n, hn, he⟩ := tr.good.bijOn.surjOn ((tr.regular hv).rad_label (ang z))
  refine ⟨n, hn, ?_⟩
  have ex : s.height p (z 0) (ang z) = x z := sub_eq_zero.mp hz.2
  rw [tr.at_angle hv (rad_ang (thin (tr.basin.ch_strip hz))) he.symm, ex, polar_repr]

lemma edge_curve (hn : rad n = 1) :
    s.arc p n (s.bow p n) = radial s.spin (Optics.edgePt (s.slice p).edge n) := by
  have hx := (tr.band n).2.trans six_two
  obtain ⟨h₁, h₂⟩ := tr.good.hit hn
  rw [bow, arc, path, Front.event, h₁, h₂,
    radial, Optics.edgePt, polar_zero, zero_add, x_polar _ hx hn,
    ang_polar _ hx hn, convene (tr.band n).1.le]
  rfl

lemma arc_end (hn : rad n = 1) :
    radInv s.spin (s.arc p n (s.bow p n)) = Optics.edgePt (s.slice p).edge n := by
  have hx := (tr.band n).2.trans six_two
  rw [tr.edge_curve hn]
  exact radInv_radial _ ((x_polar _ hx hn).trans_lt hx)

lemma meets (hn : rad n = 1) (hv : v ∈ s.post) :
    cTime (s.arc p n v) = 0 ↔ v = s.bow p n := by
  refine ⟨fun ht => ?_, fun he => he.symm ▸ congrArg (fun z => z 0) (tr.arc_end hn)⟩
  let y := radInv s.spin (s.arc p n v)
  have hs := tr.arc_strip n hv
  have hx : y ∈ strip := by
    change x (radInv _ _) ∈ Ioo _ _
    rw [x_radInv _ (thin hs)]
    exact hs
  have hm := rad_ang (thin hx)
  have ht : y 0 = 0 := ht
  have ey : radial s.spin y = s.arc p n v := radial_radInv _ (thin hs)
  have ex := (tr.profile hx ht).2.mp (ey.symm ▸ (tr.follow n hv).2.1)
  have e := polar_repr y
  rw [ht, ex] at e
  have eq := ((tr.edge_curve hm).trans (congrArg _ e)).trans ey
  obtain ⟨hem, hev⟩ := tr.same_arc hn hm hv eq.symm
  rw [hem]
  exact hev

lemma arc_cd (n) (hv : v ∈ s.post) : ContDiffAt ℝ 8 (s.arc p n) v := by
  have c := tr.path_cd hv (tr.good.rad_address n)
  have d : ContDiffAt ℝ 8 (fun v => (p, (s.slice p).address n, v)) v :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have e := c.comp v d
  exact e

omit tr in
private lemma cut_sign {a c d v : ℝ} {f : ℝ → ℝ} (h : ContinuousOn f (Icc a d))
    (ha : f a ≤ 0) (hd : 0 ≤ f d) (hz : ∀ x ∈ Icc a d, f x = 0 ↔ x = c)
    (hv : v ∈ Icc a d) : f v ≤ 0 ↔ v ≤ c := by
  constructor
  · intro he
    have hs := Icc_subset_Icc_left («b» := d) hv.1
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc hv.2 (h.mono hs) ⟨he, hd⟩
    exact hx.1.trans_eq ((hz x (hs hx)).mp e)
  · intro he
    rcases he.eq_or_lt with e|he
    · exact ((hz v hv).mpr e).le
    by_contra! hg
    have hs := Icc_subset_Icc_right («b» := a) hv.2
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc hv.1 (h.mono hs) ⟨ha, hg.le⟩
    exact (hx.2.trans_lt he).ne ((hz x (hs hx)).mp e)

lemma before (hn : rad n = 1) (hv : v ∈ s.post) :
    cTime (s.arc p n v) ≤ 0 ↔ v ≤ s.bow p n := by
  refine cut_sign (f := cTime ∘ s.arc p n) ?_ ?_ ?_ (fun _ => tr.meets hn) hv
  · intro v hv
    exact ((early_cont (tr.arc_strip n hv)).comp
      (tr.arc_cd n hv).continuousAt).continuousWithinAt
  · exact sub_nonpos.mpr (tr.gs.neg.le.trans ((le_of_lt (by norm_num)).trans
      (shift_min (tr.arc_strip n ⟨le_rfl, tr.gs.aZ.le⟩)).le))
  · have hx := (tr.follow n ⟨tr.gs.aZ.le, le_rfl⟩).1
    rw [Function.comp_apply, cTime, arc_v, convene hx.1.le]
    exact sub_nonneg.mpr (tr.gs.time_window (Ioo_subset_Icc_self hx)).2.le

lemma segment (hn : rad n = 1) (hv : v ∈ s.post) :
    s.arc p n v ∈ (b).ch ↔ v ≤ s.bow p n := by
  have hx := tr.arc_strip n hv
  have e : (b).lag (s.arc p n v) = 0 := (tr.follow n hv).2.1
  rw [← tr.before hn hv]
  exact ⟨fun hz => earlyP_t hz.1 hx, fun ht =>
    ⟨⟨hv.1, ⟨hx.1.le, hx.2⟩, e.ge, .inr ht⟩, e⟩⟩

end Trim

lemma course_zero : s.course p n 0 = s.t.a := by rw [course, mul_zero, add_zero]

lemma course_one : s.course p n 1 = s.bow p n := by
  rw [course, mul_one, add_sub_cancel]

namespace Trim
variable (tr : s.Trim p)
include tr
lemma mono (n) : StrictMono (s.course p n) :=
  fun _ _ ht => add_lt_add_right
    (mul_lt_mul_of_pos_left ht (sub_pos.mpr (tr.wind n).1)) _

lemma course_bij (n) :
    BijOn (s.course p n) (Icc 0 1) (Icc s.t.a (s.bow p n)) := by
  have hc : Continuous (s.course p n) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have h : BijOn (s.course p n) (Icc 0 1)
      (Icc (s.course p n 0) (s.course p n 1)) :=
    ⟨fun _ ht => ⟨(tr.mono n).monotone ht.1, (tr.mono n).monotone ht.2⟩,
      (tr.mono n).injective.injOn, intermediate_value_Icc zero_le_one hc.continuousOn⟩
  rwa [course_zero, course_one] at h

lemma course_post (n) (ht : t ∈ Icc (0:ℝ) 1) : s.course p n t ∈ s.post :=
  Icc_subset_Icc_right (tr.wind n).2.le ((tr.course_bij n).mapsTo ht)

lemma sail_ch (hn : rad n = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    s.sail p n t ∈ (b).ch :=
  (tr.segment hn (tr.course_post n ht)).mpr ((tr.course_bij n).mapsTo ht).2

lemma sail_bij : BijOn (Function.uncurry (s.sail p)) (nr ×ˢ Icc 0 1) (b).ch := by
  refine ⟨fun _ hu => tr.sail_ch hu.1 hu.2, ?_, ?_⟩
  · rintro ⟨n, t⟩ ⟨hn, ht⟩ ⟨m, u⟩ ⟨hm, -⟩ e
    obtain ⟨rfl, ev⟩ := tr.same_arc hn hm (tr.course_post n ht) (w := s.course p m u) e
    exact Prod.ext rfl ((tr.mono n).injective ev)
  · intro z hz
    obtain ⟨n, hn, e⟩ := tr.on_arc hz
    have hv := Ico_subset_Icc_self (tr.ch_half hz)
    have he := (tr.segment (h := h) (k := k) hn hv).mp (by rwa [e])
    obtain ⟨t, ht, et⟩ := (tr.course_bij n).surjOn ⟨hv.1, he⟩
    exact ⟨(n, t), ⟨hn, ht⟩, (congrArg _ et).trans e⟩

lemma sail_v : s.sail p n t 0 = s.t.a ↔ t = 0 :=
  course_zero (s := s) (p := p) (n := n) ▸ (tr.mono n).injective.eq_iff

lemma sail_t (hn : rad n = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    cTime (s.sail p n t) = 0 ↔ t = 1 := by
  refine (tr.meets hn (tr.course_post n ht)).trans ?_
  rw [← course_one]
  exact (tr.mono n).injective.eq_iff

lemma sail_zero (n) :
    s.sail p n 0 = (b).joint ((s.slice p).address n) := by
  have hn := tr.good.rad_address n
  rw [sail, Function.comp_apply, course_zero]
  exact tr.at_angle ⟨le_rfl, tr.gs.aZ.le⟩ hn (tr.initial hn).2

lemma sail_one (hn : rad n = 1) :
    radInv s.spin (s.sail p n 1) = Optics.edgePt (s.slice p).edge n := by
  rw [sail, Function.comp_apply, course_one, tr.arc_end hn]

end Trim

end

/-!
## Guides: smoothness, orientation, transversality

The lag is an actual defining function for the edge. Its radial
derivative has the correct sign in P by construction. At the top
it does also in F, by transversality in the tank result. Normality
of the rays likewise follows from transport in the tank.
-/

open SmoothBranching.Extensions
open Kerr Ferry AP AP.Scri Handoff Edge
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {s : Shipment} {p : Param} {z : V 4} {q : Pt}

variable {n : V 3} {t v : ℝ} {h : Lor (flat 4)} {k : ℝ}
local notation "b" => s.ship p h k

lemma via_inward {f : V 4 → ℝ} (d : ContDiffAt ℝ 2 f z)
    {g : ℝ → ℝ} (he : ∀ᶠ r in 𝓝 (x z), f (polar (z 0) r (ang z)) = g r) :
    fderiv ℝ f z (inward z) = deriv g (x z) := by
  have dp : HasDerivAt (fun r => polar (z 0) r (ang z)) (inward z) (x z) := by
    rw [inward, ← neg_one_smul ℝ]
    have h := (hasDerivAt_const (x z) (z 0)).tx
      (((hasDerivAt_id (x z)).const_sub 2).smul_const (ang z))
    exact h
  have df := (d.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    _ dp (polar_repr z).symm
  exact (df.congr_of_eventuallyEq (EventuallyEq.symm he)).deriv.symm

lemma course_deriv : HasDerivAt (s.course p n) (s.bow p n - s.t.a) t := by
  simpa only [mul_one] using! ((hasDerivAt_id t).const_mul (s.bow p n - s.t.a)).const_add s.t.a

lemma sky_cd (hx : x z < 2) :
    ContDiffAt ℝ 2 (fun y : Param × V 4 => (y.1, y.2 0, ang y.2)) (p, z) :=
  contDiffAt_fst.prodMk (((contDiff_apply ..).contDiffAt.comp _ contDiffAt_snd).prodMk
    ((contDiffAt_ang hx).comp (g := ang) (f := Prod.snd) _ contDiffAt_snd))

namespace Trim
variable (tr : s.Trim p)
include tr

lemma wake_cd (hz : z ∈ (b).ch) :
    ContDiffAt ℝ 2 (fun y : Param × V 4 => s.wake y.1 y.2) (p, z) := by
  have hv := tr.ch_half hz
  have hx := thin (tr.basin.ch_strip hz)
  have c := ((tr.depth_cd (Ico_subset_Icc_self hv) (rad_ang hx)).of_le
    (by decide : (2:ℕ∞ω) ≤ 8)).comp (p, z) (sky_cd hx)
  have d := c.sub ((contDiffAt_x hx).comp (f := Prod.snd) (p, z) contDiffAt_snd)
  refine d.congr_of_eventuallyEq ?_
  exact (continuousAt_snd.eventually (cont_time.continuousAt.eventually
    (eventually_le_nhds hv.2))).mono fun _ hy => wake_eq hy

lemma tag_cd (hz : z ∈ (b).ch) :
    ContDiffAt ℝ 2 (fun y : Param × V 4 => tag (s.slice y.1).track y.2) (p, z) := by
  have hx := thin (tr.basin.ch_strip hz)
  have c := tr.label_cd (Ico_subset_Icc_self (tr.ch_half hz)) (rad_ang hx)
  have d := (c.of_le (by decide : (2:ℕ∞ω) ≤ 8)).comp (p, z) (sky_cd hx)
  exact d

lemma sail_cd (hn : rad n = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun y : Param × V 3 × ℝ => s.sail y.1 y.2.1 y.2.2) (p, n, t) := by
  have d : ContDiffAt ℝ 8 (fun y : Param × V 3 × ℝ => (y.1, y.2.1)) (p, n, t) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  have e := (tr.edge_cd hn).comp (p, n, t) d
  have f : ContDiffAt ℝ 8 (fun y : Param × V 3 × ℝ => s.bow y.1 y.2.1) (p, n, t) := by
    have q := (contDiffAt_const (c := (1.5:ℝ))).sub e
    exact q
  have g : ContDiffAt ℝ 8 (fun y : Param × V 3 × ℝ => s.course y.1 y.2.1 y.2.2) (p, n, t) :=
    contDiffAt_const.add ((f.sub contDiffAt_const).mul contDiffAt_snd.snd)
  have c := contDiffAt_fst.prodMk (((tr.address_cd hn).comp (p, n, t) d).prodMk g)
  have r := ((tr.path_cd (tr.course_post n ht) (tr.good.rad_address n)).comp (p, n, t) c).of_le
    (by decide : (2:ℕ∞ω) ≤ 8)
  exact r

lemma lag_cd (hz : z ∈ (b).ch) : ContDiffAt ℝ 2 (b).lag z := by
  have c := (tr.wake_cd hz).comp z ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
  exact c

lemma lag_inward (hz : z ∈ (b).ch) :
    fderiv ℝ (b).lag z (inward z) = -1 := by
  have hx := thin (tr.basin.ch_strip hz)
  refine (via_inward (tr.lag_cd hz) ?_).trans ((hasDerivAt_id' (x z)).const_sub
    ((b).height (z 0) (ang z))).deriv
  filter_upwards [eventually_lt_nhds hx] with r hr
  rw [Ferry.lag, x_polar _ hr (rad_ang hx), ang_polar _ hr (rad_ang hx), polar_zero]

lemma top_inward (hz : z ∈ (b).topCH) :
    fderiv ℝ ((b).lag ∘ (b).toP) z (inward z) < 0 := by
  obtain ⟨hs, hch⟩ := (tr.basin.ch_top hz.1).mp hz
  have hn := rad_ang (thin hs)
  have hx : x z ∈ Ioo 0.4 0.6 := hz.2.2.symm ▸ tr.band (ang z)
  have c := (tr.lag_cd hch).comp (f := (b).toP) z
    ((tr.basin.toP_cd hs).of_le (by decide))
  rw [via_inward c (g := fun r => - (s.slice p).gap r (ang z))]
  · rw [deriv.fun_neg, neg_lt_zero]
    exact tr.good.transverse _ (Ioo_subset_Icc_self hx) _ hn
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with r hr
    have h := hr.2.trans six_two
    have ex := x_polar (z 0) h hn
    have m := tr.gs.meeting (p := p) (ex.symm ▸ Ioo_subset_Icc_self hr)
      ((polar_zero ..).trans hz.2.1)
    rw [ex, ang_polar _ h hn] at m
    exact m

lemma guides : (b).Guides where
  lag_cd := tr.lag_cd
  lag_inward := tr.lag_inward
  top_inward := tr.top_inward
  addr_bij := tr.good.bijOn
  ray_bij := tr.sail_bij
  ray_cd {t n} ht hn := by
    have c := (tr.sail_cd hn ht).comp (n, t)
      ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
    exact c
  ray_zero _ := tr.sail_zero _
  ray_one := tr.sail_one
  ray_v _ _ := tr.sail_v
  ray_t := tr.sail_t
  label_cd {z} hz := by
    have c := (tr.tag_cd hz).comp z ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
    exact c
  label_ray {n _} _ ht := (tr.follow n (tr.course_post n ht)).2.2
  ray_normal {n t} hn ht := by
    intro z
    have hz : z ∈ (b).ch := tr.sail_ch hn ht
    have hv := tr.course_post n ht
    let w := deriv (s.arc p n) (s.course p n t)
    have du : deriv ((b).ray n) t = (s.bow p n - s.t.a) • w :=
      (((tr.arc_cd n hv).differentiableAt (by decide)).hasDerivAt.scomp t course_deriv).deriv
    have e : (b).lag =ᶠ[𝓝 z] Edge.lag (s.slice p).track :=
      (cont_time.continuousAt.eventually (eventually_le_nhds (tr.ch_half hz).2)).mono
        fun _ hy => wake_eq hy
    obtain ⟨hw, h₁, h₂, c, hc, eq⟩ := tr.normal hv (tr.good.rad_address n)
    dsimp only
    rw [du, tr.ch_metric hz, e.fderiv_eq, map_smul, map_smul]
    have hp := sub_pos.mpr (tr.wind n).1
    refine ⟨mul_pos hp (zero_lt_one.trans_eq hw.symm), smul_eq_zero.mpr (.inr h₁),
      smul_eq_zero.mpr (.inr h₂), _, mul_pos hp hc, fun v => ?_⟩
    rw [bil, smul_dotProduct, smul_eq_mul, mul_assoc]
    exact congrArg _ (eq v)

end Trim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
