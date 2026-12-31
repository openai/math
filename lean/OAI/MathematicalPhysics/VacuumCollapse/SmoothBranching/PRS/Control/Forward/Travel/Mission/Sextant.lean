module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Rig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Radar
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Arc coordinates through a packet

Geometry for PRS III.G.4.
The chamber packet has raw ray labels `(proper, angular)`; we use the
zoom version (first label divided by the zoom unit) and adjoin an
arc parameter. Each label thus gives elapsed time T measured from
the vertex (or, for an away packet, from one unit of time before kick).
So T is a signed quantity. The arc parameter is arsinh (K T),
and ∂T/∂arc, or pace, is comparable to |T| + 1/K.

We calibrate the working cabin so that (on any needed part of the rays)
pace is equivalent to radius R. In particular the small diffraction
core is avoided in the cabin. We distinguish open water, where radius
costs are trivial, from a focal box, where estimates are made with
conormal regularity at scale R.

Here we work out this geometry up to the calibration. Inputs to the
geometry registered in `Weather`, `Sextant`.

In the second half we fit the actual (phase-warped) grid.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

section

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Port Stab.Laser.Ray

section
variable (m : Mission) [UIdx]

abbrev Home := m.b = m.i.origin
abbrev shift := Cyl.shift m.i.slot
abbrev kick := m.way.kick m.b m.i
abbrev span := m.way.span m.i
abbrev labels := m.way.labels m.i
abbrev label := m.way.label m.b
abbrev proper := m.way.proper m.b
abbrev phase := m.way.phase m.b
abbrev loc := m.way.loc m.i
abbrev chart := m.way.chart m.i
abbrev pos := m.way.place m.b m.i
abbrev On := m.way.On m.b m.i
abbrev Own (x : X) := m.On (m.label x) x
abbrev Busy := m.Along 4 0

/-- Base time for each ray (physical proper-time label as argument). -/
def base : ℝ → ℝ := if m.b = m.i.origin then m.way.clock m.i else fun _ => m.kick - 1

def deck : Deck where
  K := m.k.K
  tw := Way.tw
  w := m.way.w m.i
  lo := m.kick - m.base 0
  top := m.cut - m.i.age (m.base 0) + 0.1
  pad := m.span / 10
  gap := h m.k * m.s ^ 8

def tag (z : X) := m.way.relabel m.i (Label.unpack z)
def now (z : X) := m.deck.T z + m.base (m.tag z).1
def arc (z : X) := m.pos (m.tag z) (m.now z)

def elapsed (x : X) := x 0 - m.base (m.proper x)

def key (x : X) :=
  tx (Arc.toArc m.k.K (m.elapsed x)) (tx (m.phase x) (m.label x).2)

def Afloat (x : X) := m.Lane x ∧ m.deck.lo ≤ m.elapsed x

def Put (x y : X) := m.Box y ∧ m.χ y = x

def Moored (x : X) := ∃ y, m.Put x y

def launch := (m.way.inlet m.i 0).c.cone.launch

structure Star : Prop where
  time (p : Pnt) : p ∈ Fleet.polar Way.maxT → |p.t - (m.launch p).t| ≤ 1.05 * |p.r|
  face (p : Pnt) : p ∈ Fleet.polar Way.maxT → p.r = 0 → m.launch p = p.normal

structure Weather : Prop where
  good : m.way.Good
  has : m.site.has m.i
  H : 1 ≤ m.site.H m.i
  rim : m.rim ∈ Set.Icc 0.12 0.13
  K : 0 < m.k.K
  gap : m.k.K⁻¹ < m.deck.gap
  star : m.Star
  radar : m.Home → m.radar.Pair

/-! ### Working cabins -/

lemma lo : m.deck.lo = m.kick - m.base 0 := rfl

lemma top : m.deck.top = m.cut - (m.base 0 - m.shift) + 0.1 := rfl

lemma pad : m.deck.pad = m.span / 10 := rfl

lemma gap : m.deck.gap = h m.k * m.s ^ 8 := rfl

lemma arc_time (z) : m.arc z 0 = m.now z := rfl

lemma key_phase (x) : m.key x 1 = m.phase x := rfl

lemma base_home (h : m.Home) : m.base = m.way.clock m.i := ite_eq_left h

lemma base_away (h : ¬m.Home) : m.base = fun _ => m.kick - 1 := ite_eq_right h

lemma lo_away (h : ¬m.Home) : m.deck.lo = 1 := by simp [m.lo,m.base_away h]

variable {m} {x y z : X}

lemma lane_aperture (e : m.Lane x) : Aperture m.site m.b x := by
  obtain ⟨l,p,a,t⟩ := e
  exact ⟨_,_,p,a.trans (by norm_num),t.trans (add_lt_add_right (by norm_num) _)⟩

lemma Along.mono {a b c d : ℝ} (e : m.Along a b x) (u : a ≤ c) (v : b ≤ d) :
    m.Along c d x := by
  obtain ⟨l,p,a,t⟩ := e
  exact ⟨_,p,a.trans_le u,t.trans_le (add_le_add_right v _)⟩

lemma busy_lane (e : m.Busy x) : m.Lane x := e.mono (by norm_num) (by norm_num)

namespace Weather

variable (w : m.Weather)
include w

lemma sleeve : m.rim ∈ Way.sleeve :=
  Way.sleeve_mem ((by norm_num : (0.114:ℝ) ≤ 0.12).trans w.rim.1) (w.rim.2.trans (by norm_num))

lemma span : 0 < m.span ∧ m.span < 0.001 := ⟨w.good.span_pos w.has,w.good.span_small w.has⟩

lemma valid : m.deck.Valid :=
  ⟨w.K,Way.tw_pos,w.good.w_pos w.has,div_pos w.span.1 (by norm_num),
    lt_trans (inv_pos.mpr w.K) w.gap⟩

lemma tag_size (z) : m.way.size m.i (m.tag z) = m.deck.width z := by
  simp only [Way.size,tag,Way.relabel,mul_div_cancel_left₀ _ (w.good.ζ_pos w.has).ne']
  rfl

lemma tag_ok (e : m.deck.width z ≤ 8) : m.tag z ∈ m.labels := by
  change m.way.size m.i _ < 16
  rw [w.tag_size]
  exact e.trans_lt (by norm_num)

lemma lane_on (e : m.Lane x) : m.Own x := by
  obtain ⟨_,h,_⟩ := e
  unfold Own label
  rw [w.good.label_eq h]; exact h

lemma lane_field (e : m.Lane x) : x ∈ Way.field := w.good.on_field (w.lane_on e)

lemma active_busy (e : m.Lane x) (h : Active m.site m.b x) : m.Busy x := by
  obtain ⟨i,l,p,a,t⟩ := h
  have := (w.good.unique (w.lane_on e) p).1
  subst i
  exact ⟨_,p,a,by rw [add_zero]; exact t⟩

lemma lane_age (e : m.Lane x) : m.i.age (x 0) ≤ 100 * m.site.H m.i := by
  obtain ⟨_,_,_,t⟩ := e; unfold cut at t; linarith [w.H]

lemma T_key (x) : m.deck.T (m.key x) = m.elapsed x := Arc.exact_time w.K _

lemma tag_key (e : m.Own x) : m.tag (m.key x) = m.label x := by
  rw [tag,key,phase,w.good.phase_eq e]
  exact w.good.relabel_zoomLabel w.has _

lemma now_key (e : m.Own x) : m.now (m.key x) = x 0 := by
  rw [now,w.tag_key e,w.T_key]
  exact sub_add_cancel _ _

lemma arc_key (e : m.Own x) : m.arc (m.key x) = x := by
  rw [arc,w.now_key e,w.tag_key e]
  exact e.eq

lemma arc_key_germ (e : m.Own x) : m.arc ∘ m.key =ᶠ[𝓝 x] id :=
  (w.good.near_on e).mono fun _ h => w.arc_key h.1

lemma elapsed_arc (p : m.On (m.tag z) (m.arc z)) :
    m.elapsed (m.arc z) = m.deck.T z := by
  rw [elapsed,proper,w.good.proper_eq p,m.arc_time,now,add_sub_cancel_right]

lemma key_arc_of (p : m.On (m.tag z) (m.arc z)) : m.key (m.arc z) = z := by
  rw [key,w.elapsed_arc p,phase,label,w.good.phase_eq p,w.good.label_eq p]
  have a := w.good.zoomLabel_relabel w.has (Label.unpack z)
  show (m.way.zoomLabel m.i (m.tag z)).pack (Arc.toArc m.deck.K (m.deck.T z)) = z
  rw [tag,a,Deck.T,Arc.rev w.valid.K,Label.pack_unpack]

lemma offset {l : Label} (p : l ∈ m.labels) : |m.base l.1 - m.base 0| < 0.1 * m.span := by
  by_cases g : m.Home
  · rw [m.base_home g,Way.clock_zero]
    exact (w.good.clock_time w.has p).trans
      (mul_lt_mul_of_pos_right (by norm_num [Way.tw,Way.L]) w.span.1)
  · simpa [m.base_away g] using mul_pos (by norm_num : (0:ℝ) < 0.1) w.span.1

lemma lane_offset (p : m.Lane x) :
    |x 0 - (m.elapsed x + m.base 0)| < 0.1 * m.span := by
  rw [elapsed,← sub_sub,sub_sub_cancel]
  exact w.offset (w.lane_on p).small

lemma now_offset (p : m.tag z ∈ m.labels) :
    |m.now z - (m.deck.T z + m.base 0)| < 0.1 * m.span := by
  rw [now,add_sub_add_left_eq_sub]; exact w.offset p

lemma launched (p : m.tag z ∈ m.labels) (l : m.deck.lo ≤ m.deck.T z) :
    m.way.start m.b m.i (m.tag z) < m.now z := by
  have a : |m.kick - m.span - m.kick| ≤ m.span := by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos w.span.1]
  rw [m.lo] at l
  exact (w.good.kick_window m.b w.has p a).1.trans
    (by linarith only [l,w.span.1,(abs_lt.mp (w.now_offset p)).1])

lemma on_arc (e : m.deck.Cabin 8 z) : m.On (m.tag z) (m.arc z) := by
  have p := w.tag_ok e.width
  obtain ⟨l,_,u⟩ := w.valid.span e
  refine ⟨⟨w.has,p,w.launched p l,fun h t => ?_⟩,rfl⟩
  rw [m.arc_time,now,m.base_home h] at t
  have n : m.deck.T z = 0 := by linarith only [t]
  have r : m.deck.weight z ^ 2 = (m.k.K⁻¹)^2 := by
    unfold Deck.T at n
    rw [Deck.weight,Arc.pace_sq,n,zero_pow (by decide),zero_add]; rfl
  exact (pow_lt_pow_left₀ (w.gap.trans_le u) (inv_nonneg.mpr w.K.le)
    (by decide : 2 ≠ 0)).ne r.symm

lemma key_arc (e : m.deck.Cabin 8 z) : m.key (m.arc z) = z := w.key_arc_of (w.on_arc e)

lemma afloat (e : m.deck.Cabin 8 z) : m.Afloat (m.arc z) := by
  have p := w.on_arc e
  obtain ⟨l,u,_⟩ := w.valid.span e
  refine ⟨⟨_,p,?_,?_⟩,by rw [w.elapsed_arc p]; exact l⟩
  · rw [w.tag_size]
    exact e.width.trans_lt (by norm_num)
  · show m.now z - m.shift < _
    rw [m.top] at u
    linarith only [u,(abs_lt.mp (w.now_offset p.small)).2,w.span.2]

lemma at_rim (p : m.Lane x) :
    m.Rim x ↔ m.way.reach m.b m.i (m.label x) m.rim ≤ x 0 := by
  simpa only [Rim,not_lt] using (w.good.on_reach (w.lane_on p) w.sleeve).1.not.symm

lemma buffer (p : m.Lane x) (r : m.Rim x) :
    m.deck.lo + (8-4)*m.deck.pad ≤ m.elapsed x := by
  have a : |m.kick + m.span - m.kick| ≤ m.span := by
    rw [add_sub_cancel_left,abs_of_pos w.span.1]
  have d := (w.lane_on p).small
  have g : m.kick + m.span < x 0 :=
    ((w.good.kick_window m.b w.has d a).2.trans
      (w.good.reach_anti m.b w.has d w.sleeve Way.sleeve_kick
        (w.rim.2.trans_lt (by norm_num)))).trans_le ((w.at_rim p).mp r)
  rw [m.lo,m.pad]
  linarith only [g,w.span.1,(abs_lt.mp (w.lane_offset p)).2]

lemma rim_afloat (p : m.Lane x) (r : m.Rim x) : m.Afloat x :=
  ⟨p,by linarith only [w.buffer p r,w.valid.pad]⟩

lemma rim_cabin (b : m.Busy x) (r : m.Rim x)
    (l : (9-4)*m.deck.gap ≤ m.deck.weight (m.key x)) :
    m.deck.Cabin 4 (m.key x) := by
  have p := busy_lane b
  obtain ⟨_,h,d,t⟩ := b
  rw [w.valid.cabin,w.T_key,← w.tag_size,w.tag_key (w.lane_on p),label,w.good.label_eq h]
  refine ⟨d.le,w.buffer p r,?_,l⟩
  change x 0 - m.shift < _ at t
  rw [m.top]
  linarith only [t,w.span.2,(abs_lt.mp (w.lane_offset p)).1]

lemma high (h : m.Home) : 0 ≤ m.deck.top := by
  rw [m.top,m.base_home h,Way.clock_zero,cut]
  have t : m.way.time m.i - m.shift < Real.log 2 - 0.11 := (w.good.time_in_slot w.has).2
  linarith only [w.H,t,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Weather

/-! ### Box geometry -/

section
omit [UIdx]

lemma time_le (x : X) : |x 0| ≤ ‖x‖ := norm_le_pi_norm x _

lemma rad_two (x : X) : radius x ≤ 2*‖x‖ :=
  (rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
    (norm_sp_le _) (norm_nonneg _) (by norm_num))

lemma box_le {a : ℝ} (t : |x 0| ≤ a) (r : radius x ≤ a) : ‖x‖ ≤ a := by
  rw [← tx_sp x,norm_tx]
  exact max_le t ((norm_le_rad _).trans r)

lemma dia_small (l : ‖z‖ ≤ Way.L / 10) :
    z ∈ dia (15 * Way.L) := by
  show |z 0| + 2 * radius z < _
  linarith [time_le z,rad_two z,Way.L_pos]

lemma dia_max (l : ‖z‖ ≤ Way.L / 10) :
    z ∈ dia Way.maxT :=
  dia_mono (by norm_num [Way.maxT,Way.L]) (dia_small l)

private lemma close {f : X → X} (r : Radar.Close f) (y : X) :
    ‖f y‖ ≤ 1.01 * ‖y‖ := by
  linarith [norm_nonneg y,r.near y,rad_two y,norm_sub_norm_le (f y) y]

end

lemma Box.put (g : m.Box y) : m.Put (m.χ y) y := ⟨g,rfl⟩

namespace Weather

variable (w : m.Weather)
include w

lemma back (r : m.Box y) : ‖m.radar.back y‖ ≤ Way.L / 10 := by
  linarith only [close (w.radar r.1).back y,r.2,Way.L_pos]

lemma back_time (r : m.Box y) : |m.radar.back y 0| < 2 :=
  (time_le _).trans_lt ((w.back r).trans_lt (by norm_num [Way.L]))

lemma loc (r : m.Put x y) : m.loc x = m.radar.back y :=
  r.2 ▸ w.good.loc_chart w.has (w.back_time r.1).le

lemma chart (r : m.Put x y) : m.chart (m.loc x) = x := by rw [w.loc r]; exact r.2

lemma κ (r : m.Put x y) : m.κ x = y :=
  (congrArg m.radar.front (w.loc r)).trans ((w.radar r.1.1).right_inv y)

lemma loc_small (r : m.Put x y) : ‖m.loc x‖ ≤ Way.L / 10 := by rw [w.loc r]; exact w.back r.1

lemma diamond (r : m.Put x y) : x ∈ m.way.diamond m.i Way.maxT :=
  ⟨_,dia_max (w.loc_small r),w.chart r⟩

lemma mini (r : m.Put x y) : ‖m.way.zoom m.i x‖ ≤ 0.5 := by
  have l := w.loc_small r
  rw [← w.chart r]
  refine (w.good.chart_bound w.has (l.trans (by norm_num [Way.L]))).trans ?_
  unfold Way.L at l
  linarith only [l]

lemma tile (r : m.Put x y) : x ∈ m.way.tile m.i := (w.mini r).trans (by norm_num)

lemma box_rim (r : m.Put x y) : m.Rim x :=
  (w.good.centered _ w.has _ (w.tile r)).le.trans (le_trans (by norm_num) w.rim.1)

lemma zoom_time (r : m.Put x y) : |m.way.zoomTime m.i (x 0)| ≤ 1 :=
  w.good.tile_time w.has (w.tile r)

lemma box_time (r : m.Put x y) : |x 0 - m.base 0| ≤ m.span := by
  rw [m.base_home r.1.1,Way.clock_zero,w.good.zoomTime_abs w.has]
  exact mul_le_of_le_one_left w.span.1.le (w.zoom_time r)

lemma box_busy (r : m.Put x y) (a : Active m.site m.b x) : m.Busy x := by
  obtain ⟨i,l,p,d,t⟩ := a
  have := w.good.tile_own w.has r.1.1 (w.tile r) p
  subst i
  exact ⟨_,p,d,by rw [add_zero]; exact t⟩

lemma loc_cd (r : m.Put x y) : ContDiffAt ℝ ∞ m.loc x :=
  w.good.loc_cd w.has ((w.zoom_time r).trans (by norm_num))

lemma loc_germ (r : m.Put x y) : m.chart ∘ m.loc =ᶠ[𝓝 x] id := by
  have c : Continuous (fun x : X => |m.way.zoomTime m.i (x 0)|) :=
    ((continuous_apply 0 |>.sub continuous_const).div_const _).abs
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds
    ((w.zoom_time r).trans_lt (by norm_num : (1:ℝ)<1.2)))] with x l
  exact w.good.chart_loc w.has l.le

lemma chart_germ (r : m.Put x y) : m.loc ∘ m.chart =ᶠ[𝓝 (m.loc x)] id := by
  rw [w.loc r]
  filter_upwards [(continuous_apply (0 : Fin 4)).abs.continuousAt.eventually
    (gt_mem_nhds (w.back_time r.1))] with _ l
  exact w.good.loc_chart w.has l.le

lemma κ_cd (r : m.Put x y) : ContDiffAt ℝ ∞ m.κ x :=
  (w.radar r.1.1).front.cd.contDiffAt.comp x (w.loc_cd r)

lemma χ_cd (r : m.Box y) : ContDiffAt ℝ ∞ m.χ y :=
  (w.good.chart_cd w.has (w.back_time r).le).comp y (w.radar r.1).back.cd.contDiffAt

lemma χ_germ (r : m.Box y) : m.κ ∘ m.χ =ᶠ[𝓝 y] id := by
  have e := w.chart_germ r.put
  rw [w.loc r.put] at e
  filter_upwards [e.comp_tendsto (w.radar r.1).back.cd.continuous.continuousAt] with z h
  exact (congrArg m.radar.front h).trans ((w.radar r.1).right_inv z)

lemma κ_germ (r : m.Put x y) : m.χ ∘ m.κ =ᶠ[𝓝 x] id :=
  (w.loc_germ r).mono fun x e =>
    (congrArg m.chart ((w.radar r.1.1).left_inv (m.loc x))).trans e

lemma moored_compact : IsCompact {x | m.Moored x} := by
  change IsCompact (m.χ '' {y | m.Box y})
  refine IsCompact.image_of_continuousOn ?_ (fun y r => (w.χ_cd r).continuousAt.continuousWithinAt)
  unfold Box
  by_cases g : m.b = m.i.origin
  · simpa [g,Metric.closedBall] using isCompact_closedBall (0:X) (Way.L / 12)
  · simp [g]

lemma moored_nhds (r : m.Put x y) (l : ‖y‖ < Way.L / 12) :
    ∀ᶠ x in 𝓝 x, m.Moored x := by
  rw [← w.κ r] at l
  filter_upwards [(w.κ_cd r).continuousAt.norm.eventually (gt_mem_nhds l),w.κ_germ r] with x l e
  exact ⟨_,⟨r.1.1,l.le⟩,e⟩

lemma front_put (h : m.Home) (l : ‖z‖ ≤ Way.L / 200) (e : m.chart z = x) :
    m.Put x (m.radar.front z) :=
  ⟨⟨h,by linarith only [close (w.radar h).front z,Way.L_pos,l]⟩,
   (congrArg m.chart ((w.radar h).left_inv z)).trans e⟩

lemma split (p : m.Lane x) : m.OpenWater x ∨ m.Moored x := by
  by_cases a : ThinBox m.site m.b x
  · obtain ⟨i,z,h,g,l,e⟩ := a
    have t : x ∈ m.way.tile i :=
      w.good.diamond_tile h le_rfl ⟨z,dia_max (l.le.trans (by norm_num [Way.L])),e.symm⟩
    have := w.good.tile_own h g t (w.lane_on p)
    subst i
    exact .inr ⟨_, w.front_put g l.le e.symm⟩
  exact .inl ⟨p,a⟩

lemma thin (r : m.Put x y) (l : ‖y‖ ≤ Way.L / 500) :
    ThinBox m.site m.b x :=
  ⟨_,m.radar.back y,w.has,r.1.1,
    by linarith only [close (w.radar r.1.1).back y,l,Way.L_pos],r.2.symm⟩

/-- On rays outside the tiny box we are at definite distance from
the vertex, hence can use plain chamber regularity. -/
lemma sea_far (p : m.OpenWater x) : m.way.Far m.b m.i (x 0) := by
  intro h
  by_contra! n
  have g : m.way.On m.i.origin m.i (m.label x) x := by rw [← h]; exact w.lane_on p.1
  have b := w.good.short_bound w.has g.small (n.le.trans (by norm_num [Way.L]))
  rw [g.eq] at b
  exact p.2 ⟨_,_, w.has,h,
    b.trans_lt (by linarith only [n,Way.L_pos]),
    (w.good.chart_loc w.has (n.le.trans (by norm_num [Way.L]))).symm⟩

lemma elapsed_sea (p : m.OpenWater x) (e : m.Afloat x) :
    0.0001 * Way.L * m.span ≤ |m.elapsed x| := by
  by_cases h : m.Home
  · rw [elapsed,m.base_home h]
    have l : 0.001 * Way.L * m.span ≤ |x 0 - m.way.time m.i| := by
      rw [w.good.zoomTime_abs w.has]
      exact mul_le_mul_of_nonneg_right (w.sea_far p h) w.span.1.le
    have t := (w.good.clock_time w.has (w.lane_on p.1).small)
    change |m.way.clock m.i (m.proper x) - _| < 5 * (Way.L/100000) * m.span at t
    linarith only [l,t, abs_sub_le (x 0) (m.way.clock m.i (m.proper x)) (m.way.time m.i),
      mul_pos Way.L_pos w.span.1]
  · refine le_trans (le_trans ?_ e.2) (le_abs_self _)
    rw [m.lo_away h]
    unfold Way.L
    linarith only [w.span.2]

end Weather

/-! ### Labels in the focal chart -/

variable (m)

def half (x : X) := m.way.leg m.b m.i (m.label x) (x 0)

def polar (x : X) := signed (m.half x) (m.loc x)

/-- The direction label that freezes at the vertex. -/
def angle (x : X) := skyDrop (m.polar x).u

lemma polar_abs (x) : |(m.polar x).r| = radius (m.loc x) := by
  show |(m.half x).sign * radius _| = _
  rw [abs_mul,Half.abs_sign,one_mul,abs_of_nonneg (radius_nonneg _)]

namespace Weather

variable {m} (w : m.Weather)
include w

omit w in
lemma origin (p : m.Own x) (h : m.Home) :
    m.way.On m.i.origin m.i (m.label x) x := by rw [← h]; exact p

lemma half_germ (p : m.Own x) :
    m.half =ᶠ[𝓝 x] fun _ => m.half x := by
  filter_upwards [w.good.near_on p] with _ a
  simp only [half,label,Way.leg]
  split_ifs <;> simp_all

lemma off (p : m.Own x) (r : m.Put x y) : sp (m.loc x) ≠ 0 :=
  w.good.diamond_axis (origin p r.1.1) (w.diamond r)

lemma circle (p : m.Own x) (r : m.Put x y) : m.polar x ∈ Way.circle :=
  ⟨signed_mem _ (dia_small (w.loc_small r)) (w.off p r),
    by simp [polar,signed,Pnt.u,rad_smul,rad_dir (w.off p r),Half.abs_sign]⟩

lemma launch (p : m.Own x) (h : m.Home) (d : x ∈ m.way.diamond m.i Way.maxT) :
    (m.launch (m.polar x)).t = m.phase x ∧
      skyDrop (m.launch (m.polar x)).u = (m.label x).2 := by
  have g := (w.good.inlet_on w.has 0 (m.half x) (m.label x) d).mpr
    ⟨origin p h, by rw [← h]; rfl⟩
  have e := g.eq
  rw [Polar.Reef.Inlet.launch, w.good.inlet_toChart w.has 0 d] at e
  rw [phase,w.good.phase_eq p]
  exact ⟨congrArg Prod.fst e,(congrArg skyDrop (congrArg Prod.snd e)).trans (skyDrop_skyDir _)⟩

lemma phase (p : m.Own x) : |m.phase x| < 4 * Way.tw := by
  rw [Mission.phase,w.good.phase_eq p]
  exact w.good.label_time w.has p.small

lemma phase_loc (p : m.Own x) (r : m.Put x y) :
    |m.loc x 0 - m.phase x| ≤ 1.05 * radius (m.loc x) := by
  rw [← (w.launch p r.1.1 (w.diamond r)).1,← m.polar_abs x]
  exact w.star.time _ (signed_mem _ (dia_max (w.loc_small r)) (w.off p r))

lemma stamp_bound {a b : ℝ} (h : |a| ≤ 2) (l : |b| ≤ 2) :
    |m.way.stamp m.i a - m.way.stamp m.i b| ≤ 1 * |a-b| := by
  apply (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t u => ((w.good.stamp_cd w.has (abs_le.mpr u)).differentiableAt
      (by decide)).hasDerivAt.hasDerivWithinAt) _ (abs_le.mp l) (abs_le.mp h)
  intro t u
  obtain ⟨a,b⟩ := w.good.stamp_rate w.has (abs_le.mpr u)
  rw [Real.norm_eq_abs,abs_le]
  have c := w.good.span_small w.has
  have d := w.good.span_pos w.has
  constructor <;> linarith only [a,b,c,d]

lemma elapsed_box (p : m.Own x) (r : m.Put x y) :
    |m.elapsed x| ≤ 1.05 * radius (m.loc x) := by
  have t : x 0 = m.way.stamp m.i (m.loc x 0) :=
    (congrArg (· 0) (w.chart r).symm).trans (m.way.chart_time _ _)
  have d : m.base (m.proper x) = m.way.stamp m.i (m.phase x) := by
    rw [m.base_home r.1.1,Mission.phase,w.good.phase_eq p]
    exact w.good.clock_stamp w.has _
  have l := w.stamp_bound ((time_le _).trans ((w.loc_small r).trans (by norm_num [Way.L])))
    ((w.phase p).le.trans (by norm_num [Way.tw,Way.L]))
  rw [one_mul] at l
  rw [elapsed,t,d]
  exact l.trans (w.phase_loc p r)

lemma sign (p : m.Own x) :
    (m.half x).sign = -Focus.sign (incoming m.site m.b x) := by
  have t : m.site.way.index m.b x = m.i := w.good.index_eq p
  rw [incoming, t]; unfold half Way.leg label way
  split <;> norm_num [Half.sign, Focus.sign]

lemma angle (p : m.Own x) (r : m.Put x y) :
    m.angle x = skyDrop (-(Focus.sign (incoming m.site m.b x) • dir (sp y))) := by
  change skyDrop ((m.half x).sign • dir (sp (m.loc x))) = _
  rw [w.sign p, w.loc r, (w.radar r.1.1).back.dir,neg_smul]

end Weather
end

/-! ### Calibration -/

variable (m : Mission)

abbrev β := m.k.sub

structure Sextant : Prop where
  weather : Ev m.Weather
  fair : m.l.Fair
  rig : Way.Rig m.way m.k.K m.site.H
  price : Fine m.k m.s
  time : m.shift ≲[m.β] 1
  launch {p : Hy Pnt} : Ev (p ∈ Way.circle) → SmoothJetAt m.β 1 m.launch p
  clear : Ev m.Home → Radar.Clear m.l m.b m.P m.i m.radar
  sea_weight {x : Hy X} : Ev (m.OpenWater x) → 1 ≲[m.β] m.R x
  box_weight {z : Hy X} : Ev (m.Home ∧ ‖z‖ ≤ Way.L / 4) → m.R (m.chart z) ≐[m.β] m.rr z

lemma size (x : Hy X) :
    Ev (0 < m.R x) ∧ m.R x ≲[m.β] 1 ∧ m.k.K⁻¹ ≲[m.β] m.R x := by
  have a : Ev (m.k.K⁻¹ ≤ m.R x) := .of_forall (m.site.inv_le_radius _ _)
  have b : Ev (m.R x ≤ m.k.K⁻¹ + 1) := .of_forall (m.site.radius_le ..)
  ugrow [a,b,m.k.K_sub,m.k.K_pos]

namespace Sextant

variable {m} (s : m.Sextant) {x y z : Hy X}
include s

lemma good : Ev m.way.Good := s.weather.mono Weather.good

lemma has : Ev (m.site.has m.i) := s.weather.mono Weather.has

lemma fare : Way.Fare m.way m.i := s.rig.fare s.has

lemma span : m.span ≐[m.β] 1 := by
  unfold Mission.span; ugrow [s.fare.span,m.l.level_le_sub]

lemma ζ : m.way.ζ m.i ≐[m.β] 1 := by ugrow [s.fare.ζ,m.l.level_le_sub]

lemma kick : m.kick ≲[m.β] 1 := by
  have d : m.kick - m.shift ≲[m.β] 1 := (s.fare.kick_age m.b).mono m.l.level_le_sub
  ugrow [d,s.time]

lemma cut : m.cut ≲[m.β] 1 := by
  have a : m.site.H m.i ≲[m.β] 1 := (s.fair.H_slim s.has).1.mono m.k.slim_le
  unfold Mission.cut; ugrow [a]

omit s in
private lemma add_back {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Hy (E → F)} {x : Hy E} {c : Hy F} {b : Budget}
    (h : SmoothJetAt b 1 (fun y => f y - c) x) (a : ‖c‖ ≲[b] 1) :
    SmoothJetAt b 1 f x :=
  (h.add (.const a)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma add_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (E → ℝ)} {x : Hy E}
    (h : SmoothJetAt (Budget.level 1) 1 (fun y => m.i.age (f y)) x) :
    SmoothJetAt m.β 1 f x :=
  add_back (c := m.shift) (h.mono_budget m.l.level_le_sub) (by ugrow [s.time])

lemma clock {l : Hy Label} (p : Ev (l ∈ m.labels)) :
    SmoothJetAt m.β 1 (m.way.clock m.i) l.1 :=
  s.add_time (s.fare.clock p)

lemma base {l : Hy Label} (p : Ev (l ∈ m.labels)) :
    SmoothJetAt m.β 1 m.base l.1 := by
  by_cases h : Ev m.Home
  · exact (s.clock p).congr (h.mono fun a => (m.base_home a).eventuallyEq)
  have g : ‖m.kick - 1‖ ≲[m.β] 1 := by ugrow [s.kick]
  exact (JAt.const g).congr ((ev_not.mpr h).mono fun a => (m.base_away a).eventuallyEq)

lemma event : ‖m.way.event m.i‖ ≲[m.β] 1 := by
  have t : ‖m.way.clock m.i 0‖ ≲[m.β] 1 := (s.clock (.of_forall (m.way.zero_label m.i))).val
  have f : Ev (‖m.way.event m.i‖ ≤ 0.10 + ‖m.way.clock m.i 0‖) := by
    filter_upwards [s.good,s.has] with _ g h
    rw [m.way.clock_zero]
    refine box_le (le_add_of_nonneg_left (by norm_num)) ?_
    exact (g.near h _ (by simp)).le.trans (le_add_of_nonneg_right (norm_nonneg _))
  ugrow [t,f]

lemma ready : Deck.Ready m.k m.deck := by
  have t : ‖m.base 0‖ ≲[m.β] 1 := (s.base (.of_forall (m.way.zero_label m.i))).val
  refine ⟨s.weather.mono Weather.valid, .of_forall rfl,
    by show Way.tw ≐[m.β] 1; ugrow [Way.tw_pos],
    ⟨s.fare.w.1.mono m.l.level_le_sub,s.fare.w.2.mono m.l.level_le_sub⟩, ?_, ?_, ?_⟩
  · show m.span / 10 ≐[m.β] 1; ugrow [s.span]
  · show m.kick - m.base 0 ≲[m.β] 1; ugrow [s.kick,t]
  · show m.cut - (m.base 0 - m.shift) + 0.1 ≲[m.β] 1; ugrow [s.cut,t,s.time]

lemma loc (l : Ev (‖m.way.zoom m.i x‖ ≤ 0.5)) : SmoothJetAt m.β 1 m.loc x :=
  (s.fare.loc l).mono_budget m.l.level_le_sub

lemma chart (l : Ev (‖z‖ ≤ 0.6)) : SmoothJetAt m.β 1 m.chart z :=
  add_back ((s.fare.chart l).mono_budget m.l.level_le_sub) s.event

lemma place {q : Hy (Label × ℝ)} (p : Ev (q.1 ∈ m.labels))
    (a : Ev (m.way.start m.b m.i q.1 ≤ q.2)) (u : Ev (m.i.age q.2 ≤ 100 * m.site.H m.i)) :
    SmoothJetAt m.β 1 (Function.uncurry m.pos) q :=
  add_back (s.rig.ray s.has p a u).place s.event

lemma lane_cost (p : Ev (m.Lane x)) : ‖x‖ ≲[m.β] 1 := by
  have g : Ev (m.Own x) := filter_all _ => (¡s.weather).lane_on ¡p
  apply viaNorm (g.mono fun e => e.eq.symm)
  exact (s.place (q := (m.label x, x 0)) (g.mono fun e => e.small) (g.mono fun e => e.after.le)
    (filter_all _ => (¡s.weather).lane_age ¡p)).val

lemma elapsed (p : Ev (m.Lane x)) : m.elapsed x ≲[m.β] 1 := by
  have g : Ev (m.label x ∈ m.labels) := filter_all _ => ((¡s.weather).lane_on ¡p).small
  change x 0 - m.base (m.label x).1 ≲[m.β] 1
  vgrow [s.lane_cost p,(s.base g).val]

lemma key (p : Ev (m.Lane x)) : ‖m.key x‖ ≲[m.β] 1 := by
  have g : Ev (m.Own x) := filter_all _ => (¡s.weather).lane_on ¡p
  have d : Ev (|m.phase x| < 4 * Way.tw) := filter_all _ => (¡s.weather).phase ¡g
  have l : ‖m.label x‖ ≲ 1 := s.fare.label (g.mono fun e => e.small)
  unfold Mission.key
  fvgrow [d,l, Arc.cost _ (s.elapsed p)]

lemma clock_range (r : Ev (m.Put x y)) : Ev (|m.loc x 0| ≤ Way.L / 10) :=
  filter_all _ => (time_le _).trans ((¡s.weather).loc_small ¡r)

end Sextant

/-- Points under the raw arc chart. -/
def Riding [UIdx] (x z : X) := m.Lane x ∧ m.key x = z

namespace Weather
variable {m} [UIdx] (w : m.Weather) {x z : X}
include w

lemma riding (e : m.deck.Cabin 8 z) : m.Riding (m.arc z) z :=
  ⟨(w.afloat e).1,w.key_arc e⟩

lemma ride (p : m.Riding x z) :
    m.arc z = x ∧ m.On (m.tag z) x ∧ m.now z = x 0 ∧ m.deck.T z = m.elapsed x := by
  obtain ⟨p,rfl⟩ := p
  have h := w.lane_on p
  exact ⟨w.arc_key h, by rw [w.tag_key h]; exact h,w.now_key h,w.T_key _⟩

lemma vertex (h : m.Home) {l : Label} (p : l ∈ m.labels) :
    sp (m.loc (m.pos l (m.base l.1))) = 0 := by
  have e := m.way.chart_center m.i (l.1/m.way.ζ m.i)
  rw [mul_div_cancel₀ _ (w.good.ζ_pos w.has).ne'] at e
  rw [m.base_home h,Mission.pos,h,w.good.vertex w.has p,← e,Mission.loc,
    w.good.loc_chart w.has,sp_tx]
  exact (w.good.label_time w.has p).le.trans (by norm_num [Way.tw,Way.L])

lemma path {y : X} {q : Label × ℝ} (p : m.Riding x z) (r : m.Put x y)
    (e : q ∈ segment ℝ (m.tag z,m.now z) (m.tag z,m.base (m.tag z).1)) :
    q.1 ∈ m.labels ∧ m.way.start m.b m.i q.1 ≤ q.2 ∧ m.i.age q.2 ≤ 100 * m.site.H m.i ∧
      ‖m.way.zoom m.i (m.pos q.1 q.2)‖ ≤ 0.5 := by
  obtain ⟨_,on,t,_⟩ := w.ride p
  have h := r.1.1
  rw [t,m.base_home h,segment_symm] at e
  have d : q.1 = m.tag z := by
    obtain ⟨a,b,_,_,f,rfl⟩ := e; simp [← add_smul,f]
  have l : q.2 ∈ Set.uIcc (m.way.clock m.i (m.tag z).1) (x 0) := by
    obtain ⟨a,b,u,v,f,rfl⟩ := e
    rw [← segment_eq_uIcc]
    exact ⟨_,_,u,v,f,rfl⟩
  rw [On,h] at on
  rw [d,Mission.pos,h]
  have a := w.good.diamond_segment on le_rfl (w.diamond r) _ l
  refine ⟨on.small,le_trans (le_min (w.good.start_clock w.has on.small).le on.after.le) l.1,?_,?_⟩
  · have age := (w.good.tile_slot w.has (w.good.diamond_tile w.has le_rfl a)).2
    rw [Way.place_time] at age
    linarith only [age,w.H,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨z,g,eq⟩ := a
  have b := Way.dia_small g
  rw [← eq]
  refine (w.good.chart_bound w.has (b.le.trans (by norm_num [Way.maxT,Way.L]))).trans ?_
  unfold Way.maxT Way.L at b
  linarith only [b]

end Weather

namespace Sextant
variable {m} (s : m.Sextant) {x y z : Hy X}
include s

lemma limit (p : Ev (m.Riding x z)) : ‖z‖ ≲[m.β] 1 :=
  viaNorm (p.right.mono Eq.symm) (s.key p.left)

lemma pose (p : Ev (m.Riding x z)) : Ev (m.arc z = x) :=
  filter_all _ => ((¡s.weather).ride ¡p).1

lemma mounted (p : Ev (m.Riding x z)) : Ev (m.On (m.tag z) x) :=
  filter_all _ => ((¡s.weather).ride ¡p).2.1

lemma pace (p : Ev (m.Riding x z)) :
    Ev (0 < m.deck.weight z) ∧ m.deck.weight z ≲[m.β] 1 ∧
      m.deck.weight z ≐[m.β] m.k.K⁻¹ + |m.elapsed x| := by
  have e : Ev (m.deck.T z = m.elapsed x) := filter_all _ => ((¡s.weather).ride ¡p).2.2.2
  ugrow [e,s.ready.weight z,m.k.K_sub,s.elapsed p.left,m.k.K_pos]

lemma T (p : Ev (m.Riding x z)) :
    SmoothJetAt m.β (m.deck.weight z) m.deck.T z :=
  (Arc.forward s.ready.pos ((JAt.id (s.limit p)).apply 0)).1

lemma tag (l : ‖z‖ ≲[m.β] 1) : SmoothJetAt m.β 1 m.tag z := by
  unfold Mission.tag Way.relabel Label.unpack
  simp only
  fjgrow [l,s.ζ]

lemma start (p : Ev (m.Riding x z)) :
    SmoothJetAt m.β 1 (fun z => m.base (m.tag z).1) z :=
  (s.tag (s.limit p)).fst.comp_left (s.base ((s.mounted p).mono fun e => e.small))

lemma now (p : Ev (m.Riding x z)) : SmoothJetAt m.β 1 m.now z :=
  ((s.T p).mono (s.pace p).2.1).add (s.start p)

lemma arc (p : Ev (m.Riding x z)) : SmoothJetAt m.β 1 m.arc z := by
  have g := s.mounted p
  have j := s.place (q := (m.tag z,x 0)) (g.mono fun e => e.small) (g.mono fun e => e.after.le)
    (filter_all _ => (¡s.weather).lane_age ¡p.left)
  apply ((s.tag (s.limit p)).prodMk (s.now p)).comp_left (g := Function.uncurry m.pos)
  exact j.congr_point (filter_all _ => Prod.ext rfl ((¡s.weather).ride ¡p).2.2.1.symm)

/-- Spatial cost from comparison with the moving vertex. -/
lemma sight (p : Ev (m.Riding x z)) (r : Ev (m.Put x y)) :
    SmoothJetAt m.β (m.deck.weight z) (fun a => sp (m.loc (m.arc a))) z := by
  have j := s.tag (s.limit p)
  refine (sj_chord (u := fun q => sp (m.loc (m.pos q.1 q.2))) ?_
    (j.prodMk (s.now p)) (j.prodMk (s.start p)) (fun q e => ?_)).congr ?_
  · simpa [Prod.mk_sub_mk,Mission.now] using
      (JAt.zero (F := Label)).prodMk (s.T p)
  · have c : Ev (q.1 ∈ m.labels ∧ m.way.start m.b m.i q.1 ≤ q.2 ∧
        m.i.age q.2 ≤ 100 * m.site.H m.i ∧ ‖m.way.zoom m.i (m.pos q.1 q.2)‖ ≤ 0.5) :=
      filter_all _ => (¡s.weather).path ¡p ¡r ¡e
    have k := (s.place c.left c.right.left c.right.right.left).comp_left (s.loc c.right.right.right)
    change SmoothJetAt m.β 1 (fun q => m.loc (m.pos q.1 q.2)) q at k
    fjgrow [k]
  · filter_upwards [s.weather,s.mounted p,r,j.sm] with _ w h a c
    filter_upwards [c.continuousAt.eventually ((m.way.labels_open m.i).mem_nhds h.small)]
      with z g
    rw [w.vertex a.1.1 g, sub_zero]; rfl

end Sextant

lemma sizes (x : Hy X) :
    Ev (0 < m.rr x ∧ 0 ≤ radius x) ∧
    m.rr x ≐[m.β] radius x + m.k.K⁻¹ ∧
    ‖sp x‖ ≐[m.β] radius x ∧ radius x ≲[m.β] ‖x‖ := by
  unfold rr; ugrow [rr_size m.k x,size_radius x,radius_le x]

namespace Sextant
variable {m} (s : m.Sextant) {x y z : Hy X}
include s

lemma split (p : Ev (m.Lane x)) :
    Ev (m.OpenWater x) ∨ ∃ y : Hy X, Ev (m.Put x y) :=
  (ev_or.mp (show Ev (m.OpenWater x ∨ m.Moored x) from
    filter_all _ => (¡s.weather).split ¡p)).imp_right ev_exists.mp

lemma own (p : Ev (m.Lane x)) : Ev (m.Own x) := filter_all _ => (¡s.weather).lane_on ¡p

lemma chart_eq (r : Ev (m.Put x y)) : Ev (m.chart (m.loc x) = x) :=
  filter_all _ => (¡s.weather).chart ¡r

lemma loc_small (r : Ev (m.Put x y)) : Ev (‖m.loc x‖ ≤ Way.L / 10) :=
  filter_all _ => (¡s.weather).loc_small ¡r

lemma loc_eq (r : Ev (m.Put x y)) : Ev (m.loc x = m.radar.back y) :=
  filter_all _ => (¡s.weather).loc ¡r

lemma κ_eq (r : Ev (m.Put x y)) : Ev (m.κ x = y) :=
  filter_all _ => (¡s.weather).κ ¡r

lemma front_eq (r : Ev (m.Put x y)) : Ev (m.radar.front (m.loc x) = y) := s.κ_eq r

lemma bay (r : Ev (m.Put x y)) :
    radius (m.loc x) ≐[m.β] radius y ∧
    m.R x ≐[m.β] m.rr (m.loc x) ∧ m.R x ≐[m.β] m.rr y := by
  have g := s.box_weight (r.left.left.and
    ((s.loc_small r).mono fun h => h.trans (by norm_num [Way.L])))
  have e : Ev (m.R (m.chart (m.loc x)) = m.R x) := (s.chart_eq r).mono (congrArg m.R)
  have l : Ev (0.99 * radius y ≤ radius (m.loc x) ∧ radius (m.loc x) ≤ 1.01 * radius y) := by
    filter_upwards [r,s.weather] with _ d w
    rw [w.loc d]
    exact (w.radar d.1.1).back.ratio _
  ugrow [g,e,l,m.sizes y,m.sizes (m.loc x),m.k.K_pos]

lemma calibration (p : Ev (m.Riding x z)) (a : Ev (m.Afloat x)) :
    m.R x ≐[m.β] m.deck.weight z := by
  rcases s.split p.left with d | ⟨y,r⟩
  · have g : Ev (0.0001 * Way.L * m.span ≤ |m.elapsed x|) :=
      filter_all _ => (¡s.weather).elapsed_sea ¡d ¡a
    ugrow [s.pace p,m.size x,s.sea_weight d,g,s.span,
      s.weather.mono Weather.span,Way.L_pos,m.k.K_pos]
  · have g : Ev (|m.elapsed x| ≤ 1.05 * radius (m.loc x)) :=
      filter_all _ => (¡s.weather).elapsed_box ¡(s.own p.left) ¡r
    have l : ‖sp (m.loc x)‖ ≲[m.β] m.deck.weight z :=
      viaNorm (filter_all _ => by rw [¡(s.pose p)]) (s.sight p r).val
    ugrow [s.pace p,s.bay r,g,l,m.sizes (m.loc x),m.k.K_pos]

lemma admit (p : Ev (m.Busy x)) (r : Ev (m.Rim x))
    (g : m.deck.gap ≺[m.β] m.R x) : Ev (m.deck.Cabin 4 (m.key x)) := by
  have d : Ev (m.Afloat x) :=
    filter_all _ => (¡s.weather).rim_afloat (busy_lane ¡p) ¡r
  have q : Ev (m.Riding x (m.key x)) := filter_all _ => ⟨(¡d).1,rfl⟩
  have l : Ev ((9-4)*m.deck.gap ≤ m.deck.weight (m.key x)) := by
    ugrow [s.calibration q d,s.pace q,g]
  exact filter_all _ => (¡s.weather).rim_cabin ¡p ¡r ¡l

end Sextant

/-! ### Loupes -/

abbrev Scope := Loupe m.β

def deckScope (x : Hy X) : m.Scope := Loupe.plain m.β x

def boxScope (x : Hy X) : m.Scope :=
  Loupe.tile m.β (m.rr (m.loc x)) (m.loc x) m.loc m.chart

def Seat (x : Hy X) (c : m.Scope) : Prop :=
  (Ev (m.OpenWater x) ∧ c = m.deckScope x) ∨
    (∃ y : Hy X, Ev (m.Put x y) ∧ c = m.boxScope x)

namespace Sextant

variable {m} (s : m.Sextant) {x y z : Hy X} {c : m.Scope} {ρ : Hy ℝ}
include s

lemma seat (p : Ev (m.Lane x)) : ∃ c, m.Seat x c := by
  rcases s.split p with h | ⟨y,h⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · exact ⟨_,.inr ⟨_,h,rfl⟩⟩

lemma tile (r : Ev (m.Put x y)) (e : m.R x ≐[m.β] ρ) :
    Loupe.Tile m.β ρ (m.rr (m.loc x)) (m.loc x) x m.loc m.chart where
  size := by ugrow [s.bay r,e,m.sizes (m.loc x),m.size x]
  z_cost := by ugrow [s.loc_small r]
  sp_cost := by ugrow [s.bay r,e,m.sizes (m.loc x),m.k.K_pos]
  eq := s.chart_eq r
  near := s.chart ((s.loc_small r).mono fun h => h.trans (by norm_num [Way.L]))
  view := s.loc (filter_all _ => (¡s.weather).mini ¡r)
  left := filter_all _ => (¡s.weather).chart_germ ¡r
  right := filter_all _ => (¡s.weather).loc_germ ¡r

lemma box_tile (r : Ev (m.Put x y)) :
    Loupe.Tile m.β (m.R x) (m.rr (m.loc x)) (m.loc x) x m.loc m.chart :=
  s.tile r (by ugrow [])

lemma box_center (r : Ev (m.Put x y)) : (m.boxScope x).Center (m.R x) x :=
  (s.box_tile r).center

lemma center (u : m.Seat x c) (e : m.R x ≐[m.β] ρ) : c.Center ρ x := by
  rcases u with ⟨d,rfl⟩ | ⟨y,r,rfl⟩
  · exact Loupe.plain_center (s.lane_cost d.left) (by ugrow [e,s.sea_weight d,m.size x])
  · exact (s.tile r e).center

lemma fits (u : m.Seat x c) (p : Ev (m.Riding x z)) (a : Ev (m.Afloat x)) :
    c.Fits m.arc z := by
  rcases u with ⟨_,rfl⟩ | ⟨y,r,rfl⟩
  · exact Loupe.plain_fits (s.arc p) (s.pose p)
  · exact (s.tile r (s.calibration p a)).fits (s.arc p) (s.pose p) (s.sight p r)

end Sextant

/-! ### Transitions to radar -/

abbrev Mag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : Hy X) (A : Hy ℝ) (f : Hy (X → E)) :=
  Magnify m.β 1 (m.rr y) y A f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Sextant

variable {m} (s : m.Sextant) {x y z : Hy X} {A : Hy ℝ} {f : Hy (X → E)}

lemma dev {g : Hy (X → X)} (t : Radar.Straight m.k g) (z : Hy X) :
    m.Mag z (m.rr z) (fun v => g v - v) := by
  obtain ⟨_,p,q⟩ := t.near z
  exact (q.mono (by ugrow [p])).mono_budget (Budget.base_le _)

private lemma transition {g : Hy (X → X)}
    (t : Radar.Straight m.k g) (l : ‖z‖ ≲[m.β] 1) (d : ‖y‖ ≲[m.β] 1)
    (q : m.rr z ≐[m.β] m.rr y) (e : Ev (g z = y))
    (j : m.Mag y A f) :
    m.Mag z A (f ∘ g) := by
  have a := dev t z
  have h := m.sizes z
  have v : m.Mag z 1 g := by
    have p : m.Mag z 1 id := Magnify.of_sj (.id l) (by ugrow []) (by ugrow [l,h,m.k.K_sub])
    exact ((a.mono (by ugrow [l,h,m.k.K_sub])).add p).congr
      (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
  have b : m.Mag z (m.rr z) (fun x => sp (g x)) := by
    have p : m.Mag z (m.rr z) sp := Magnify.sp 1 (by ugrow [h,m.k.K_pos])
    exact ((sj_sp a).add p).congr
      (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
  refine j.via (f := g ∘ zoom 1 (m.rr z) z) (.of_forall one_ne_zero)
    (rr_ne m.k y) (by simpa only [Function.comp_apply,zoom_zero]) ?_ ?_
  · exact (v.apply 0).sub (.const (by vgrow [d]))
  · exact (b.mono q.1).sub (.const (by ugrow [m.sizes y,m.k.K_pos]))

include s

lemma radar_iff (r : Ev (m.Put x y)) :
    (m.boxScope x).SJ A f ↔ m.Mag y A (f ∘ m.χ) := by
  have t := (s.clear r.left.left).globe.tuning
  have l : ‖m.loc x‖ ≲[m.β] 1 := (s.box_tile r).z_cost
  have d : ‖y‖ ≲[m.β] 1 := by ugrow [r.left.right]
  have g : m.rr (m.loc x) ≐[m.β] m.rr y := by ugrow [s.bay r]
  change m.Mag (m.loc x) A (f ∘ m.chart) ↔ _
  constructor
  · exact transition t.back d l ⟨g.2,g.1⟩ ((s.loc_eq r).mono Eq.symm)
  · intro h
    refine (transition t.front l d g (s.front_eq r) h).congr ?_
    exact filter_all _ => .of_forall fun _ =>
      congrArg (f ∘ m.chart) ((¡t.pair).left_inv _).symm

lemma view (r : Ev (m.Put x y)) (h : m.Mag y A f) :
    (m.boxScope x).SJ A (f ∘ m.κ) := by
  rw [s.radar_iff r]
  exact h.local_eq (filter_all _ => ((¡s.weather).χ_germ (¡r).1).mono fun _ e => congrArg f e)

end Sextant

/-! ### Away from the small arc gap -/

/-- Points beyond the arc gap (up to subpower margins). -/
def Deep (x : Hy X) := m.deck.gap ≲[m.β] m.R x

def Bright [UIdx] (y : X) := Real.log m.k.K ^ 4 ≤ m.k.K * radius y

/-- Raw labels are regular on the loupe. The phase gradient also is,
and fixes points up to scale R, in the sense of `Pinned`. -/
structure Bearings (x : Hy X) (c : m.Scope) : Prop where
  labels : c.SJ 1 m.key
  phase : c.SJ 1 (grad m.phase)
  pin : c.Pinned (m.R x) x m.phase
  angle : (m.R x ≺[m.β] 1) →
    c.SJ (m.R x) (fun y => m.angle y - (m.label y).2)

namespace Sextant

variable {m} (s : m.Sextant) {x y z : Hy X} {c : m.Scope}
include s

lemma deep (p : Ev (m.Riding x z)) (d : Ev (m.deck.Cabin 8 z)) : m.Deep x := by
  have a : Ev (m.Afloat x) :=
    filter_all _ => by rw [← ¡(s.pose p)]; exact (¡s.weather).afloat ¡d
  have t : Ev (0 < m.deck.gap ∧ m.deck.gap ≤ m.deck.weight z) :=
    filter_all _ => ⟨(¡s.ready.valid).gap,((¡s.ready.valid).span ¡d).2.2⟩
  unfold Deep; ugrow [s.calibration p a,t]

lemma power (d : m.Deep x) : m.k.K⁻¹ ≺[m.β] m.R x := by
  unfold Deep at d; simp only [gap] at d
  ugrow [d,s.price.info]

lemma bright (r : Ev (m.Put x y)) (d : m.Deep x) :
    Ev (m.Bright y ∧ m.Bright (m.loc x)) ∧
      m.rr (m.loc x) ≲[m.β] radius (m.loc x) := by
  unfold Bright
  have k : (Real.log m.k.K)^4 ≲[m.β] 1 := by ugrow [m.k.log_slim,m.k.slim_le]
  ugrow [s.power d,s.bay r,m.sizes y,m.sizes (m.loc x),k,m.k.K_pos]

end Sextant

/-! ### Conormal bearings -/

private def face (p : Pnt) : Pnt := (p.t,0,p.u)

private lemma face_segment {p q : Pnt} (h : p ∈ Way.circle) (e : q ∈ segment ℝ p (face p)) :
    q ∈ Way.circle := by
  obtain ⟨a,b,u,v,t,rfl⟩ := e
  have d : a • p + b • face p = (p.t, a * p.r, p.u) := by
    rcases p with ⟨_,_,_⟩
    simp [face,Pnt.t,Pnt.r,Pnt.u,← add_mul,← add_smul,t]
  rw [d]
  have l : |a * p.r| ≤ |p.r| := by
    rw [abs_mul,abs_of_nonneg u]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact ⟨⟨lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by norm_num))) h.1.1,
    h.1.2⟩, h.2⟩

namespace Weather

variable {m} [UIdx] (w : m.Weather) {x y : X}
include w

private lemma face_eq (h : m.Home) (p : m.Own x) (d : x ∈ m.way.diamond m.i Way.maxT) :
    m.launch (face (m.polar x)) = face (m.polar x) := by
  have n := w.good.diamond_axis (origin p h) d
  have g : m.polar x ∈ Fleet.polar Way.maxT :=
    signed_mem _ (w.good.diamond_loc w.has le_rfl x d).1 n
  have a : rad (m.polar x).u = 1 := by
    change rad ((m.half x).sign • dir (sp (m.way.loc m.i x))) = 1
    rw [rad_smul,rad_dir n,Half.abs_sign,mul_one]
  have b : face (m.polar x) ∈ Fleet.polar Way.maxT := by
    refine ⟨?_,g.2⟩
    change |(m.polar x).t| + 2*|(0:ℝ)| < _
    rw [abs_zero]
    linarith only [g.1,abs_nonneg (m.polar x).r]
  rw [w.star.face _ b rfl]
  change ((m.polar x).t, (0 : ℝ), dir (m.polar x).u) = _
  simp [face,dir,a]

private lemma read (p : m.Own x) (r : m.Put x y) :
    ∀ᶠ x in 𝓝 x,
      let d := m.launch (m.polar x) - m.launch (face (m.polar x))
      m.phase x - m.loc x 0 = d.t ∧ (m.label x).2 - m.angle x = skyDrop d.u := by
  filter_upwards [w.good.near_on p,(w.good.diamond_open w.has le_rfl).mem_nhds
    (w.diamond r)] with x a b
  have d := w.launch a.1 r.1.1 b
  rw [w.face_eq r.1.1 a.1 b]
  dsimp only
  rw [← d.1,← d.2]
  exact ⟨rfl,rfl⟩

private lemma elapsed_germ (p : m.Own x) (r : m.Put x y) :
    m.elapsed =ᶠ[𝓝 x] fun a =>
      m.way.stamp m.i (m.loc a 0) - m.way.stamp m.i (m.phase a) := by
  filter_upwards [w.good.near_on p,w.loc_germ r] with x a e
  have b : m.way.stamp m.i (m.loc x 0) = x 0 :=
    (m.way.chart_time _ _).symm.trans (congrArg (· 0) e)
  rw [b, Mission.phase,w.good.phase_eq a.1,Mission.elapsed,m.base_home r.1.1,w.good.clock_stamp w.has]
  rfl

end Weather

lemma loupe_chord {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {b : Budget} {c : Loupe b} {x : Hy X} {ρ A : Hy ℝ} {f g : Hy (X → F)} {u : Hy (F → G)}
    (t : c.Center ρ x) (h : c.SJ A (fun y => f y - g y)) (p : c.SJ 1 f) (q : c.SJ 1 g)
    (d : ∀ z : Hy F, Ev (z ∈ segment ℝ (f x) (g x)) → SmoothJetAt b 1 u z) :
    c.SJ A (fun y => u (f y) - u (g y)) :=
  sj_chord h p q fun z e => d z (filter_all _ => by rw [← ¡t.eq]; exact ¡e)

private lemma dropCost {b : Budget} {c : Loupe b} {A : Hy ℝ} {f : Hy (X → V 3)}
    (u : c.SJ A f) : c.SJ A (fun x => skyDrop (f x)) :=
  .pi fun i => u.apply i.castSucc

namespace Sextant

variable {m} (s : m.Sextant) {x y : Hy X} {A : Hy ℝ}
include s

lemma focus (r : Ev (m.Put x y)) {f : Hy (X → E)} (h : m.Mag (m.loc x) A f) :
    (m.boxScope x).SJ A (f ∘ m.loc) :=
  h.congr (filter_all _ => (¡(s.box_tile r).open_tile).mono fun _ e => congrArg f e)

section
variable (p : Ev (m.Own x)) (r : Ev (m.Put x y)) (d : m.Deep x)
include p r d

private lemma direction :
    (m.boxScope x).SJ 1 m.polar ∧
    (m.boxScope x).SJ 1 (face ∘ m.polar) ∧
    (m.boxScope x).SJ (m.R x) (fun z => m.polar z - face (m.polar z)) := by
  have sign : (m.boxScope x).SJ 1 (fun z => (m.half z).sign) := by
    have e : ‖(m.half x).sign‖ ≲[m.β] 1 := by simp only [Real.norm_eq_abs,Half.abs_sign]; ugrow []
    exact (s.box_center r).congr (JAt.const e)
      (filter_all _ => ((¡s.weather).half_germ ¡p).mono fun _ u => congrArg Half.sign u)
  have a : Ev (0 < radius (m.loc x)) :=
    filter_all _ => radius_pos.mpr ((¡s.weather).off ¡p ¡r)
  have b := (s.bright r d).2
  have t := (s.box_tile r).see_loc.apply 0
  have u := (sign.smul (s.focus r (mag_dir 1 a b))).mono (show 1*1 ≲[m.β] 1 by ugrow [])
  have l : (m.boxScope x).SJ (m.R x) (fun z => (m.polar z).r) :=
    (sign.smul (s.focus r (mag_radius 1 a b))).mono (by ugrow [s.bay r,m.sizes (m.loc x),m.k.K_pos])
  refine ⟨t.prodMk ((l.mono (m.size x).2.1).prodMk u),t.prodMk (JAt.zero.prodMk u),?_⟩
  apply ((JAt.zero (F := ℝ)).prodMk (l.prodMk (JAt.zero (F := V 3)))).congr
  exact .of_forall (.of_forall fun _ => Prod.ext (sub_self _) (Prod.ext (sub_zero _) (sub_self _)))

private lemma delta :
    (m.boxScope x).SJ (m.R x) (fun t => m.phase t - m.loc t 0) ∧
    (m.boxScope x).SJ (m.R x) (fun t => (m.label t).2 - m.angle t) := by
  obtain ⟨a,b,h⟩ := s.direction p r d
  have g := s.box_center r
  have j := loupe_chord g h a b (fun _ e => s.launch
    (filter_all _ => face_segment ((¡s.weather).circle ¡p ¡r) ¡e))
  exact ⟨g.congr j.fst (filter_all _ => ((¡s.weather).read ¡p ¡r).mono fun _ e => e.1),
    g.congr (dropCost j.snd.snd) (filter_all _ => ((¡s.weather).read ¡p ¡r).mono fun _ e => e.2)⟩

lemma phase : (m.boxScope x).SJ 1 m.phase :=
  (((s.delta p r d).1.mono (m.size x).2.1).add ((s.box_tile r).see_loc.apply 0)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma angular : (m.boxScope x).SJ 1 (fun t => (m.label t).2) :=
  (((s.delta p r d).2.mono (m.size x).2.1).add (dropCost
    (f := fun t => (m.polar t).u) (s.direction p r d).1.snd.snd)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

private lemma elapsed_cost : (m.boxScope x).SJ (m.R x) m.elapsed := by
  have g := s.box_center r
  refine g.congr (loupe_chord g ?_ ((s.box_tile r).see_loc.apply 0) (s.phase p r d)
    (u := m.way.stamp m.i) (fun z e => s.add_time (s.fare.stamp ?_)))
    (filter_all _ => (¡s.weather).elapsed_germ ¡p ¡r)
  · exact (s.delta p r d).1.neg.congr (.of_forall (.of_forall fun _ => (neg_sub ..).symm))
  · filter_upwards [s.clock_range r,s.weather,p,e] with _ a w p e
    rw [segment_eq_uIcc] at e
    exact abs_le.mpr (Set.uIcc_subset_Icc (abs_le.mp (a.trans (by norm_num [Way.L])))
      (abs_le.mp ((w.phase p).le.trans (by norm_num [Way.tw,Way.L]))) e)

lemma gradient : (m.boxScope x).SJ 1 (grad m.phase) := by
  have c := s.box_center r
  have h := (s.delta p r d).1
  have g := (s.box_tile r).view.apply 0
  apply JAt.pi; intro i
  have k : (m.boxScope x).SJ 1 (fun t => pd i (m.phase - fun t => m.loc t 0) t +
      pd i (fun t => m.loc t 0) t) :=
    ((c.der h i).mono (by ugrow [])).add (c.lift (g.pd i))
  refine c.congr (v := pd i m.phase) k ?_
  filter_upwards [c.sm (s.phase p r d),g.sm] with _ a b
  filter_upwards [
    (a.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide),
    (b.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide)] with t a b
  rw [pd_sub (a.differentiableAt (by decide)) (b.differentiableAt (by decide)), sub_add_cancel]

end

lemma lane_bill (q : Ev (m.OpenWater x)) :
    Way.LaneBill m.way m.β m.b m.i x :=
  s.rig.lane (s.own q.left) (filter_all _ => (¡s.weather).sea_far ¡q)
    (filter_all _ => (¡s.weather).lane_age (¡q).1)

variable {c : m.Scope}

private lemma arc_head (a : Ev (m.Afloat x)) (u : m.Seat x c)
    (h : c.SJ (m.R x) m.elapsed) :
    c.SJ 1 (Arc.toArc m.k.K ∘ m.elapsed) := by
  have p : Ev (m.Riding x (m.key x)) := a.mono fun h => ⟨h.1,rfl⟩
  have e := (s.center u (ρ := m.R x) (by ugrow [])).eq
  have d := e.mono (congrArg m.elapsed)
  exact Arc.backward (W := m.k) h (by ugrow [d,s.calibration p a,s.pace p,m.k.K_pos]) (m.size x).2.1

lemma bearings (a : Ev (m.Afloat x)) (d : m.Deep x) (u : m.Seat x c) :
    m.Bearings x c := by
  have p := s.own a.left
  have g := s.center (ρ := m.R x) u (by ugrow [])
  have t := s.arc_head a u
  rcases u with ⟨e,rfl⟩ | ⟨y,r,rfl⟩
  · have l := s.lane_bill e
    have k := s.sea_weight e
    have b : SmoothJetAt m.β 1 m.elapsed x :=
      ((JAt.id (s.lane_cost a.left)).apply 0).sub
        (l.proper.comp_left (s.base (p.mono fun e => e.small)))
    exact ⟨sj_tx (t (b.mono k)) (sj_tx l.phase l.label.snd),
      .pi (fun i => l.phase.pd i),Loupe.pinned_reg g k,fun h => False.elim (h k)⟩
  · obtain ⟨v,h⟩ := s.delta p r d
    have b := s.box_tile r
    exact ⟨sj_tx (t (s.elapsed_cost p r d))
      (sj_tx (s.phase p r d) (s.angular p r d)),s.gradient p r d,
      b.pinned.shift (b.see_loc.apply 0) v,
      fun _ => h.neg.congr (.of_forall (.of_forall fun _ => (neg_sub ..).symm))⟩

end Sextant
end

/-!
# Fitting a grid to a phase

For diffraction, PRS III.G4. Before solving transport along rays,
we warp the labels of the Way. This pins the phase coordinate to
the actual phase of the carrier; at small radii we also pin the angular
coordinate to the angle of the cone point. This is in coordinates
(arc variable and raw labels) keeping arc fixed.

Here we put the warp in place, in particular checking the grid estimates
for the profile argument. We pay with the surface estimates, at
the end verified using canonicity.
-/

open SmoothBranching.Extensions

open WJ Ultra Stab.Laser Stab.Laser.Focus
open _root_.Filter Gauge MeasureTheory
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Port Stab.Laser.Ray

variable (m : Mission)

/-! ### Surface inputs -/

abbrev Φ : Hy (X → ℝ) := m.P.Φ
abbrev A : Hy (X → Bundle) := m.P.A
abbrev g : Hy (X → Mat 4 4) := m.P.g
abbrev raw : Hy (X → Mat 4 4) := rawG m.way m.b

/-- Main geometric estimates in a loupe. -/
structure Surface (x : Hy X) (c : m.Scope) : Prop where
  drift : c.SJ (m.k.a^2) (fun y => m.g y - m.raw y)
  raw : c.SJ 1 m.raw
  symm : Ev (m.g x).IsSymm
  neg : Ev ((m.g x).det < 0)
  det : 1 ≲[m.β] (m.g x).det
  ray (j) : Ev (formAt m.raw m.key 1 (Damp.sky j) =ᶠ[𝓝 x] 0)
  eik : pairG (m.g x) (grad m.Φ x) (grad m.Φ x) ≲[m.β] m.k.a^2/(m.k.K*m.R x)
  phase : c.SJ (m.R x * m.k.a^2) (fun y => m.Φ y - m.phase y)
  carrier : c.SJ (1/m.R x) m.A
  quiet : Ev (¬m.Busy x) → Ev (m.A =ᶠ[𝓝 x] 0)
  coeff : c.SJ 1 m.coeff

structure Charts : Prop extends m.Sextant where
  surface {x : Hy X} {c : m.Scope} : Ev (m.Afloat x) → m.Deep x → m.Seat x c → m.Surface x c

/-! ### Warp -/

abbrev D : Hy ℝ := stem m.k m.s

section
variable [UIdx]

def slip (z : X) : X :=
  let x := m.arc z
  let q := Leg.near.cut m.D (m.deck.weight z)
  tx 0 (tx (m.Φ x - m.phase x) (q • (m.angle x - (m.label x).2)))

/-- Adjustment to the raw labels. -/
def step (z : X) := m.deck.gate 7 7.5 z • m.slip z

def warp (z : X) := z + m.step z

def unwarp := Function.invFun m.warp

def go := m.arc ∘ m.unwarp
def back := m.warp ∘ m.key

def net : Net := ⟨m.go, m.back, m.deck.weight, m.g, m.key, m.raw⟩

lemma warp_time (z) : m.warp z 0 = z 0 := by
  simp [warp,step,slip]

variable {m} {x : X}

lemma Weather.back_eq (w : m.Weather) (p : m.Own x) (e : m.deck.Cabin 7 (m.key x)) :
    m.back x 1 = m.Φ x ∧
    (0 < m.D → m.deck.weight (m.key x) ≤ m.D → sp (sp (m.back x)) = m.angle x) := by
  rw [Mission.back,Function.comp_apply,warp,step,e.gate (by norm_num),one_smul,slip,w.arc_key p]
  refine ⟨show m.phase x + (m.Φ x - m.phase x) = _ by abel,fun b r => ?_⟩
  rw [Leg.cut,shade.one (by norm_num) ((div_le_one b).mpr r), one_smul]
  exact add_sub_cancel _ _

end

lemma cabin_up {m : Mission} {z : Hy X} {a b : ℝ} (e : Ev (m.deck.Cabin a z))
    (p : a ≤ b := by norm_num) : Ev (m.deck.Cabin b z) :=
  e.mono fun h => h.mono p

lemma Sextant.split_cost {m : Mission} (s : m.Sextant) :
    Ev (0 < m.D) ∧ m.D ≺[m.β] 1 ∧ m.k.a^2 ≺[m.β] m.D := by
  unfold D stem; ugrow [s.price.info]

namespace Charts

variable {m} (s : m.Charts) {x z : Hy X}
include s

lemma quiet (a : Ev (m.Afloat x)) (d : m.Deep x) (h : Ev (¬m.Busy x)) :
    Ev (m.A =ᶠ[𝓝 x] 0) :=
  let ⟨_,u⟩ := s.seat a.left
  (s.surface a d u).quiet h

lemma slip (e : Ev (m.deck.Cabin 8 z)) : SmoothJetAt m.β m.D m.slip z := by
  have p : Ev (m.Riding (m.arc z) z) := filter_all _ => (¡s.weather).riding ¡e
  have a : Ev (m.Afloat (m.arc z)) := filter_all _ => (¡s.weather).afloat ¡e
  obtain ⟨c,u⟩ := s.seat a.left
  have d := s.deep p e
  have f := s.fits u p a
  apply sj_tx JAt.zero
  refine sj_tx ((f.sj (s.surface a d u).phase).mono (by ugrow [s.split_cost,m.size (m.arc z)])) ?_
  by_cases l : m.R (m.arc z) ≲[m.β] m.D
  · exact ((Leg.near.cut_sj (s.ready.forward e).2).smul
      (f.sj ((s.bearings a d u).angle (by ugrow [l,s.split_cost])))).mono (by ugrow [l])
  apply JAt.zero.congr
  have q : Ev (2*m.D < m.deck.weight z) := by ugrow [l,s.calibration p a,s.pace p]
  filter_upwards [q,s.split_cost.1] with _ r d
  filter_upwards [(m.deck.weight_cont.tendsto _).eventually (lt_mem_nhds r)] with y r
  rw [Leg.cut,shade.zero (by norm_num) ((le_div_iff₀ d).mpr r.le),zero_smul]

lemma step (z : Hy X) : SmoothJetAt m.β m.D m.step z := by
  by_cases h : Ev (m.deck.Cabin 7.5 z)
  · exact ((s.ready.gate (by norm_num) (by norm_num) z).smul (s.slip (cabin_up h))).mono (by ugrow [])
  apply JAt.zero.congr
  filter_upwards [ev_not.mpr h] with _ n
  filter_upwards [Deck.away_gate (by norm_num : (7:ℝ) < 7.5) n] with y g
  rw [Mission.step,g,Pi.zero_apply,zero_smul]

end Charts

/-! ### Inverse warp -/

structure Knot [UIdx] : Prop where
  left (z) : m.unwarp (m.warp z) = z
  right (z) : m.warp (m.unwarp z) = z

private lemma bijective (e : X → X)
    (h : ∀ z, DifferentiableAt ℝ e z ∧ ‖fderiv ℝ e z‖ ≤ 1/2) :
    Function.Bijective (fun z => z + e z) := by
  have l : LipschitzWith (1/2) e := lipschitzWith_of_nnnorm_fderiv_le
    (fun z => (h z).1) (fun z => NNReal.coe_le_coe.mp (by simpa using (h z).2))
  have c (z) : ContractingWith (1/2) (fun y => z - e y) :=
    ⟨by norm_num, by simpa using (LipschitzWith.const z).sub l⟩
  constructor
  · intro x y f
    exact ((c _).fixedPoint_unique (sub_eq_iff_eq_add.mpr f.symm)).trans
      ((c _).fixedPoint_unique (sub_eq_iff_eq_add.mpr rfl)).symm
  · exact fun z => ⟨_,(sub_eq_iff_eq_add.mp (c z).fixedPoint_isFixedPt).symm⟩

namespace Charts
open scoped Ultra.JGrow

variable {m} (s : m.Charts) {z : Hy X}
include s

lemma knot : Ev m.Knot := by
  have h : Ev (∀ z, DifferentiableAt ℝ m.step z ∧ ‖fderiv ℝ m.step z‖ ≤ 1/2) :=
    ev_forall.mpr fun z => ((s.step z).sm.mono (fun d => d.differentiableAt (by decide))).and
      (by ugrow [(s.step z).fderiv.val,s.split_cost])
  filter_upwards [h] with _ g
  obtain ⟨a,b⟩ := bijective _ g
  exact ⟨Function.leftInverse_invFun a,Function.rightInverse_invFun b⟩

lemma undo : Ev (∀ z, m.unwarp z - z = -m.step (m.unwarp z)) := by
  filter_upwards [s.knot] with _ a z
  exact sub_eq_iff_eq_add.mpr (by
    nth_rw 3 [← a.right z]
    rw [warp]; abel)

lemma small (z : Hy X) : ‖m.unwarp z - z‖ ≲[m.β] m.D :=
  viaNorm (s.undo.mono fun e => e z) (by simpa using (s.step (m.unwarp z)).val)

private lemma down {f : Hy (X → X)} (h : SmoothJetAt m.β m.D f z) :
    SmoothJetAt Budget.base (√m.D) f z :=
  ⟨fun k => ⟨(h.jet k).cd, by ugrow [(h.jet k).bound,s.split_cost]⟩, fun _ => h.sm⟩

lemma unwarp (l : ‖z‖ ≲[m.β] 1) : SmoothJetAt m.β 1 m.unwarp z := by
  let q : Hy X := m.unwarp z
  have b : ‖q‖ ≲[m.β] 1 := by unfold q; vgrow! [s.small z,s.split_cost,l]
  let e : Hy (X → X) := fun v => m.step (q + v) - m.step q
  let u : Hy (X → X) := fun v => m.unwarp (z + v) - q
  have h : SmoothJetAt m.β m.D e 0 := by
    unfold e; jgrow [s.step (q + 0),(s.step q).val,b]
  have t : SmoothJetAt Budget.base 1 u 0 := by
    apply sj_small_inverse (s.down h) (.of_forall (by simp [e])) (by ugrow [s.split_cost])
    filter_upwards [s.knot] with _ k
    refine .of_forall fun v => ?_
    have d : z + (v + e v) = m.warp (q + v) := by
      calc
        _ = m.warp q + _ := by rw [show m.warp q = z from k.right z]
        _ = _ := by unfold warp e; abel
    unfold u; rw [d,k.left,add_sub_cancel_left]
  have t : SmoothJetAt m.β 1 u (z-z) := by simpa using t.mono_budget (Budget.base_le m.β)
  have g : SmoothJetAt m.β 1 (fun v => u (v-z) + q) z := by jgrow [t,b,l]
  simpa [u] using g

lemma difference (l : ‖z‖ ≲[m.β] 1) :
    SmoothJetAt m.β m.D (fun z => m.unwarp z - z) z :=
  ((s.unwarp l).comp_left (s.step _)).neg.congr (s.undo.mono fun e => .of_forall e)

end Charts

/-! ### Cabin geometry and grid -/

/-- The part of the net corresponding to the working (warped-coordinate) cabin. -/
def Aboard [UIdx] (x z : X) := m.deck.Cabin 6 z ∧ m.go z = x

lemma board [UIdx] {z : X} (e : m.deck.Cabin 6 z) : m.Aboard (m.go z) z := ⟨e,rfl⟩

/-- The phase is the warped phase-coordinate, and in the focal near field
the warped angle coordinate truly freezes on the direction at the vertex. -/
structure BearingsPlus (x : Hy X) (z : Hy X) : Prop where
  lane : Ev (m.Lane x)
  afloat : Ev (m.Afloat x)
  deep : m.Deep x
  rev : Ev (m.back x = z)
  elapsed : Ev (m.deck.T z = m.elapsed x)
  weight : m.R x ≐[m.β] m.deck.weight z
  phase : Ev (row m.back 1 =ᶠ[𝓝 x] m.Φ)
  angle : Ev (m.deck.weight z ≤ m.D → sp (sp z) = m.angle x)
  grid {c : m.Scope} : m.Seat x c →
    Grid m.k m.s (m.deck.weight z) c m.net z x

lemma Knot.time {m : Mission} [UIdx] (k : m.Knot) (z) : m.unwarp z 0 = z 0 :=
  (m.warp_time _).symm.trans (congrArg (· 0) (k.right z))

lemma Knot.germ {m : Mission} [UIdx] (k : m.Knot) (w : m.Weather) {x} (p : m.Own x) :
    m.go ∘ m.back =ᶠ[𝓝 x] id := by
  simpa only [EventuallyEq,Function.comp_apply,go,back,k.left] using w.arc_key_germ p

namespace Charts

variable {m} (s : m.Charts) {x z : Hy X}
include s

lemma capture (p : Ev (m.Busy x)) (r : Ev (m.Rim x)) (l : m.deck.gap ≺[m.β] m.R x) :
    Ev (m.deck.Cabin 4.5 (m.back x)) ∧ Ev (m.Aboard x (m.back x)) := by
  have d : Ev (m.deck.Cabin 4.5 (m.back x)) := by
    refine s.ready.perturb (by norm_num) (by norm_num) (s.admit p r l)
      (.of_forall (m.warp_time _)) ?_
    simp only [back,Function.comp_apply,warp,add_sub_cancel_left]
    ugrow [(s.step (m.key x)).val,s.split_cost]
  exact ⟨d,(cabin_up d).and (filter_all _ =>
    ((¡s.knot).germ ¡s.weather ¡(s.own (p.mono busy_lane))).eq_of_nhds)⟩

lemma room (b : Ev (m.Aboard x z)) : Ev (m.deck.Cabin 6.5 (m.unwarp z)) :=
  s.ready.perturb (by norm_num) (by norm_num) b.left (s.knot.mono fun e => e.time z)
    (by ugrow [s.small z,s.split_cost])

lemma ride (b : Ev (m.Aboard x z)) : Ev (m.Riding x (m.unwarp z)) := by
  have g : Ev (m.deck.Cabin 8 (m.unwarp z)) := cabin_up (s.room b)
  exact filter_all _ => by rw [← ¡b.right]; exact (¡s.weather).riding ¡g

private lemma back_germ (b : Ev (m.Aboard x z)) : Ev (m.back ∘ m.go =ᶠ[𝓝 z] id) := by
  filter_upwards [s.room b,(s.unwarp (s.ready.limit (cabin_up b.left))).sm,s.weather,s.knot]
    with _ e c w k
  filter_upwards [c.continuousAt.eventually (e.nhds (show (6.5:ℝ)<8 by norm_num))] with y g
  exact (congrArg m.warp (w.key_arc g)).trans (k.right y)

private lemma grid (b : Ev (m.Aboard x z)) (a : Ev (m.Afloat x)) (d : m.Deep x)
    (r : Ev (m.back x = z)) (l : m.R x ≐[m.β] m.deck.weight z)
    (f : Ev (row m.back 1 =ᶠ[𝓝 x] m.Φ))
    {c : m.Scope} (u : m.Seat x c) :
    Grid m.k m.s (m.deck.weight z) c m.net z x := by
  have e := s.center u l
  have j := s.bearings a d u
  have h := s.surface a d u
  have t : c.Fits m.go z :=
    (s.fits u (s.ride b) a).comp (s.unwarp (s.ready.limit (cabin_up b.left))) (.of_forall rfl)
  have shift : c.SJ (m.R x * m.k.a^2) (fun y => row m.back 1 y - m.phase y) :=
    e.congr h.phase (f.mono fun eq => eq.mono fun _ E => congrArg (· - _) E)
  refine {
    size := by ugrow [l,m.size x,s.ready.pos,s.ready.weight z]
    center := e
    labels := j.labels
    phase := j.phase
    ray := h.ray
    raw := h.raw
    drift := h.drift
    symm := h.symm
    neg := h.neg
    det := h.det
    price := s.price
    eq := b.right
    rev := r
    germ := filter_all _ => (¡s.knot).germ ¡s.weather ¡(s.own a.left)
    fits := t
    step := fun i n => ?_
    scale := (s.ready.forward (cabin_up b.left)).2
    exact_scale := .of_forall rfl
    warp := ?_
    shift := shift.mono (by ugrow [l])
    eik := ?_ }
  · have p := j.pin.shift (ψ := row m.back 1) (j.labels.apply 1)
      (shift.mono (by ugrow [s.price.info]))
    exact (p.step t b.right ((s.back_germ b).mono fun g => g.mono fun _ E => congrArg (· 1) E)
      i n).trans l.1
  · refine (j.labels.comp_left (s.step _)).congr (.of_forall (.of_forall fun y => ?_))
    exact add_sub_cancel_left _ _
  · have et : Ev (dRow m.net.back 1 x = grad m.Φ x) :=
      f.mono fun a => funext fun i => a.pd_eq
    apply via (filter_all _ => by rw [formAt,¡et])
    exact h.eik.trans (by ugrow [l])

/-- Cabin geometry of the phase-fitted net. -/
lemma track (b : Ev (m.Aboard x z)) : m.BearingsPlus x z := by
  have p := s.ride b
  have t : Ev (m.deck.Cabin 8 (m.unwarp z)) := cabin_up (s.room b)
  have a : Ev (m.Afloat x) :=
    filter_all _ => by rw [← ¡b.right]; exact (¡s.weather).afloat ¡t
  have d := s.deep p t
  have e : Ev (m.deck.Cabin 6.5 (m.key x)) :=
    filter_all _ => by rw [¡p.right]; exact ¡(s.room b)
  have r : Ev (m.back x = z) :=
    filter_all _ => (congrArg m.warp ¡p.right).trans ((¡s.knot).right z)
  have q := s.own a.left
  obtain ⟨c,u⟩ := s.seat a.left
  have f : Ev (row m.back 1 =ᶠ[𝓝 x] m.Φ) := by
    have j := (s.center u (ρ := m.R x) (by ugrow [])).sm (s.bearings a d u).labels
    filter_upwards [e,j,q,s.weather] with _ e c q w
    filter_upwards [c.continuousAt.eventually (e.nhds (show (6.5:ℝ)<7 by norm_num)),
      w.good.near_on q] with _ e q
    exact (w.back_eq q.1 e).1
  have l : m.R x ≐[m.β] m.deck.weight z := by
    have w : Ev (m.deck.weight (m.unwarp z) = m.deck.weight z) :=
      s.knot.mono fun k => congrArg (Arc.pace _) (k.time _)
    ugrow [s.calibration p a,w]
  refine ⟨a.left,a,d,r,?_,l,f,?_,fun v => s.grid b a d r l f v⟩
  · filter_upwards [r,s.weather] with _ r w
    rw [← r,Deck.T,back,Function.comp_apply,m.warp_time]
    exact w.T_key x
  filter_upwards [q,s.weather,e,s.split_cost.1,r] with _ q w e d r
  rw [← r]; intro j
  rw [Deck.weight,back,Function.comp_apply,m.warp_time] at j
  exact (w.back_eq q (e.mono (by norm_num))).2 d j

lemma regular (b : Ev (m.Aboard x z)) :
    Ev (ContDiffAt ℝ ∞ m.back x ∧ ContDiffAt ℝ ∞ m.A x ∧ ContDiffAt ℝ ∞ m.Φ x) := by
  have k := s.track b
  obtain ⟨c,u⟩ := s.seat k.lane
  have t := k.grid u
  have j : c.SJ 1 (row m.back 1) := t.back.apply 1
  exact (t.center.sm t.back).and ((t.center.sm (s.surface k.afloat k.deep u).carrier).and
    (t.center.sm (t.center.congr j (k.phase.mono EventuallyEq.symm))))

lemma neighborhood (b : Ev (m.Aboard x z)) (e : Ev (m.deck.Cabin 4.5 z)) :
    Ev (∀ᶠ x in 𝓝 x, m.Aboard x (m.back x)) := by
  have t := s.track b
  filter_upwards [(s.regular b).left,s.weather,s.knot,t.rev,e,s.own t.lane] with _ c w k r e p
  rw [← r] at e
  exact (c.continuousAt.eventually (e.nhds (by norm_num))).and (k.germ w p)

end Charts

/-! ### Propagation under a rim

Labels change with arc time after warping. To keep an exact rim we
check that crossings are still one-way. Indeed, if outside the rim,
pace since the source has been substantial, and the label change has
only small speed. So one-way crossing follows by differentiating time
minus rim arrival time.
-/

section
variable [UIdx]

private def adjust (z : X) :=
  m.base (m.tag z).1 - m.way.reach m.b m.i (m.tag z) m.rim

private def drift (z : X) (t : ℝ) :=
  z + (m.unwarp (tx t (sp z)) - tx t (sp z))

private def mark (z : X) (t : ℝ) :=
  Arc.elapsed m.deck.K t + m.adjust (m.drift z t)

namespace Weather
variable {m} (w : m.Weather) {x x' z : X}
include w

private lemma sign_mark {u : X} (k : m.Knot)
    (p : m.Riding x (m.unwarp u)) (g : sp u = sp z) :
    m.Rim x ↔ 0 ≤ m.mark z (u 0) := by
  have a : m.tag (m.drift z (u 0)) = m.tag (m.unwarp u) := by
    have d : sp (m.drift z (u 0)) = sp (m.unwarp u) := by
      rw [drift,← g,tx_sp]
      change sp z + (_ - _) = _
      rw [← g]; exact add_sub_cancel ..
    exact congrArg (fun v => m.tag (tx 0 v)) d
  obtain ⟨_,on,t,_⟩ := w.ride p
  rw [mark,adjust,a,← add_sub_assoc,sub_nonneg,w.at_rim p.1,label,w.good.label_eq on]
  rw [← t,Mission.now,Deck.T,k.time]

private lemma outside (a : m.Afloat x) (n : ¬m.Rim x) (h : m.Home) :
    m.elapsed x ≤ -(0.0001 * Way.L * m.span) := by
  have p : m.OpenWater x :=
    (w.split a.1).resolve_right fun ⟨_,r⟩ => n (w.box_rim r)
  have l : m.elapsed x < 0 := by
    rw [Mission.elapsed,m.base_home h,sub_neg]
    by_contra! e
    have on := origin (w.lane_on a.1) h
    have b := w.good.out_rad w.has on.small e
    rw [on.eq] at b
    exact n (b.le.trans (le_trans (by norm_num) w.rim.1))
  linarith only [w.elapsed_sea p a, abs_of_neg l]

private lemma pace_lower (a : m.Afloat x) (a' : m.Afloat x') (n : ¬m.Rim x)
    (t) (l : Arc.elapsed m.deck.K t ∈ Set.Icc (m.elapsed x') (m.elapsed x)) :
    0.0001 * Way.L * m.span ≤ Arc.pace m.deck.K t := by
  have d : 0.0001 * Way.L * m.span ≤ |Arc.elapsed m.deck.K t| := by
    by_cases h : m.Home
    · linarith only [l.2,w.outside a n h,neg_le_abs (Arc.elapsed m.deck.K t)]
    refine le_trans ?_ (a'.2.trans (l.1.trans (le_abs_self _)))
    rw [m.lo_away h]; unfold Way.L; linarith only [w.span.2]
  refine d.trans ((sq_le_sq₀ (abs_nonneg _) (Arc.pos w.valid.K _).le).mp ?_)
  rw [sq_abs,Arc.pace_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Weather
end

namespace Charts
variable {m} (s : m.Charts) {x x' z z' : Hy X}
include s

private lemma adjust (e : Ev (m.deck.Cabin 8 z)) : SmoothJetAt m.β 1 m.adjust z := by
  have t := s.tag (s.ready.limit e)
  have l : Ev (m.tag z ∈ m.labels) := filter_all _ => (¡s.weather).tag_ok (¡e).width
  have b : ‖m.rim‖ ≲[m.β] 1 := by
    have q : Ev (0.12 ≤ m.rim ∧ m.rim ≤ 0.13) := s.weather.mono Weather.rim
    ugrow [q]
  have j : SmoothJetAt m.β 1 (fun p : Label × ℝ => m.way.reach m.b m.i p.1 p.2)
      (m.tag z, m.rim) := s.add_time (s.fare.reach m.b l (s.weather.mono Weather.sleeve))
  unfold Mission.adjust
  have a := t.fst.comp_left (s.base l)
  have c := (t.prodMk (.const b)).comp_left j
  exact a.sub c

private lemma adjust_step (e : Ev (m.deck.Cabin 6 z)) {t : Hy ℝ} (l : t ≲[m.β] 1) :
    Step m.β m.D t (m.adjust (m.drift z t)) (m.adjust ∘ m.drift z) := by
  have a := s.ready.limit (cabin_up e)
  have u : SmoothJetAt m.β 1 (fun v => tx v (sp z)) t := by fjgrow [a,l]
  have j : SmoothJetAt m.β m.D (fun v => m.drift z v - z) t := by
    simpa [drift] using u.comp_left (s.difference u.val)
  have r : Step m.β m.D t (m.drift z t) (m.drift z) :=
    ⟨.of_forall rfl, by simpa using j.sub (.const j.val)⟩
  refine r.comp (by ugrow [s.split_cost]) (s.adjust (s.ready.perturb (by norm_num)
    (by norm_num) e (filter_all _ => by simp [drift,(¡s.knot).time]) ?_))
  ugrow [s.split_cost,j.val]

private lemma flux (e : Ev (m.deck.Cabin 6 z)) {t : Hy ℝ} (l : t ≲[m.β] 1)
    (d : Ev (0.0001 * Way.L * m.span ≤ Arc.pace m.deck.K t)) :
    Ev (ContinuousAt (m.mark z) t ∧ 0 < deriv (m.mark z) t) := by
  let f : Hy (ℝ → ℝ) := fun v => m.adjust (m.drift z v) - m.adjust (m.drift z t)
  have j : SmoothJetAt m.β m.D f t := (s.adjust_step e l).move
  have b : deriv f t ≲[m.β] m.D := by
    unfold deriv
    vgrow [j.fderiv.val]
  have p : Ev (0 < Arc.pace m.deck.K t + deriv f t) := by
    ugrow [d,b,s.span,s.weather.mono Weather.span,Way.L_pos,s.split_cost]
  filter_upwards [p,j.sm] with _ h c
  have a : HasDerivAt (m.mark z) (Arc.pace m.deck.K t + deriv f t) t := by
    have u := (c.differentiableAt (by decide)).hasDerivAt.add_const (m.adjust (m.drift z t))
    simp only [f,sub_add_cancel] at u
    exact (Arc.der ..).add u
  exact ⟨a.continuousAt, a.deriv.symm ▸ h⟩

lemma rim (b : Ev (m.Aboard x z)) (b' : Ev (m.Aboard x' z'))
    (r : Ev (m.Rim x')) (l : Ev (z' 0 ≤ z 0)) (g : Ev (sp z' = sp z)) :
    Ev (m.Rim x) := by
  by_contra h
  have a := s.track b
  have a' := s.track b'
  have j : Ev (∀ t ∈ Set.Icc (z' 0) (z 0),
      ContinuousAt (m.mark z) t ∧ 0 < deriv (m.mark z) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun e => s.flux b.left ?_ ?_
    · vgrow [e.left,e.right,s.ready.limit (cabin_up b.left),s.ready.limit (cabin_up b'.left)]
    · filter_upwards [s.weather,ev_not.mpr h,a.afloat,a'.afloat,a.elapsed,a'.elapsed,e]
        with _ w n p p' k k' u
      apply w.pace_lower p p' n
      rw [← k,← k']
      exact ⟨(Arc.mono w.valid.K).monotone u.1,(Arc.mono w.valid.K).monotone u.2⟩
  apply h
  filter_upwards [s.weather,s.knot,s.ride b,s.ride b',g,l,r,j] with _ w k p p' g l r j
  exact (w.sign_mark k p rfl).mpr (((w.sign_mark k p' g).mp r).trans
    ((strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t e => (j t e).1.continuousWithinAt)
      (fun t e => (j t (interior_subset e)).2)).monotoneOn
      (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l) l))

end Charts

/-! ### Obtaining the surface estimates -/

open EAlg

namespace Weather
variable {m} [UIdx] (w : m.Weather) {x y : X}
include w

private lemma flow (p : m.Own x) (j : Fin 2) :
    fderiv ℝ (row m.key (Damp.sky j)) x (m.way.velocity m.b x) = 0 := by
  let Y := row m.key (Damp.sky j)
  have a : DifferentiableAt ℝ Y x := differentiableAt_pi.mp
    ((w.good.label_cd ⟨_,_,p⟩).differentiableAt (by decide)).snd j
  have e : HasFDerivAt Y (fderiv ℝ Y x) (m.way.place m.b m.i (m.label x) (x 0)) := by
    rw [p.eq]; exact a.hasFDerivAt
  apply (e.comp_hasDerivAt _ (w.good.deriv_place p)).unique
  apply (hasDerivAt_const _ ((m.label x).2 j)).congr_of_eventuallyEq
  have c : Continuous (fun t : ℝ => (m.label x,t)) := continuous_const.prodMk continuous_id
  filter_upwards [(c.tendsto _).eventually ((w.good.pass_open _ _).mem_nhds p.toPass)]
    with t q
  exact congrArg (fun l => l.2 j) (w.good.label_eq
    (show m.On (m.label x) (m.pos (m.label x) t) from ⟨q,rfl⟩))

private lemma cross (p : m.Own x) (j : Fin 2) :
    formAt m.raw m.key 1 (Damp.sky j) x = 0 := by
  let N := m.way.nullVec m.b x
  have d : N = N 0 • m.way.velocity m.b x :=
    (smul_inv_smul₀ (w.good.null_ne ⟨_,_,p⟩) N).symm
  have b : rad (sp x) < 0.138 := w.good.on_field p
  have t := w.good.sliced m.b (b.le.trans (by norm_num))
  have k : (m.raw x).IsSymm := Reduced.psym_sym _
  have e : (m.way.met m.b x)⁻¹ *ᵥ m.way.k m.b x = -(N 0 • m.way.velocity m.b x) :=
    neg_eq_iff_eq_neg.mp d
  rw [formAt,pairG,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,k.eq,
    dotProduct_comm,dRow,grad_dot]
  change fderiv ℝ _ x (_ *ᵥ grad (m.way.phase m.b) x) = _
  rw [w.good.grad_phase p,raw,rawG,Reduced.psym_decode,Way.base,Reduced.decode_encode_sliced t,
    Matrix.mulVec_smul,Matrix.smul_mulVec,e]
  simp [w.flow p]

lemma ray (p : m.Own x) (j) :
    formAt m.raw m.key 1 (Damp.sky j) =ᶠ[𝓝 x] 0 :=
  (w.good.near_on p).mono fun _ e => w.cross e.1 j

end Weather

lemma bool_select (x : Hy Bool) : ∃ b : Bool, Ev (x = b) := by
  rcases ev_or.mp (show Ev (x = true ∨ x = false) from .of_forall (Bool.eq_or_eq_not x true))
    with a|a <;> exact ⟨_,a⟩

private lemma symb_eq (g : Mat 4 4) (v : X) : pairG g v v = symb g v := by
  simp [pairG,symb,Matrix.mulVec,dotProduct,boxJet,Finset.mul_sum,mul_left_comm]

private lemma det_move {b : Budget} {p q : Hy (Mat 4 4)}
    (l : ‖p‖ ≲[b] 1) (r : ‖q‖ ≲[b] 1) : ‖p.det - q.det‖ ≲[b] ‖p-q‖ := by
  refine via_chord (u := Matrix.det) l r fun z e => ?_
  have g := JAt.id (s := True) (segment_cost l r e)
  show SmoothJetAt b 1 (fun a => (id a).det) z
  simp only [Matrix.det_apply']
  refine JAt.sum fun σ _ => ?_
  simp only [id_eq,Fin.prod_univ_four]
  fjgrow [g,segment_cost l r e]

abbrev sign [UIdx] := incoming m.site m.b

lemma log_big : 1 ≺ Real.log m.k.K := by ugrow [m.k.huge.log.one_strict]

structure Atlas : Prop extends m.Sextant where
  canon : Pattern.Canon m.l m.b m.P
  bounds : Pattern.Bounds m.l m.b m.P

namespace Sextant

variable {m} (s : m.Sextant) {x y : Hy X}
include s

lemma in_field (p : Ev (m.Lane x)) : Ev (x ∈ Way.field) :=
  filter_all _ => (¡s.weather).lane_field ¡p

lemma bay_field (r : Ev (m.Put x y)) : Ev (x ∈ Way.field) :=
  filter_all _ => ((¡s.weather).box_rim ¡r).trans_lt
    ((¡s.weather).rim.2.trans_lt (by norm_num))

lemma sharp (e : Ev (m.Box y)) (l : Ev (m.Bright y)) :
    Radar.Sharp m.l m.b m.P m.i m.radar y := by
  unfold Bright at l
  refine (s.clear e.left).sharp _ ((e.right.mono fun r => r.trans (by norm_num [Way.L])).and ?_)
  unfold FarY; ugrow [l,m.log_big,m.k.log_pos]

lemma cone (r : Ev (m.Put x y)) (l : Ev (m.Bright y)) (p : Ev (m.Lane x)) :
    Ev (m.Φ ∘ m.χ =ᶠ[𝓝 y] Focus.cone (m.sign x)) ∧
      (m.boxScope x).SJ (m.R x * m.k.a^2) (fun a => m.Φ a - m.phase a) := by
  obtain ⟨e,j⟩ := (s.sharp r.left l).carrier (filter_all _ => by
    change Aperture _ _ (m.χ y); rw [¡r.right]; exact lane_aperture ¡p)
  exact ⟨filter_all _ => by rw [← ¡r.right]; exact ¡e,
    (s.radar_iff r).mpr (j.mono (by ugrow [s.bay r]))⟩

end Sextant

namespace Atlas

variable {m} (s : m.Atlas) {x y : Hy X}
include s

lemma pattern (h : Ev m.Home) :
    Pattern.Core m.l m.b (m.way.base m.b) m.g m.P m.i :=
  s.canon.core _ (s.has.and h)

lemma lamp (r : Ev (m.Put x y)) (l : Ev (m.Bright y)) :
    Pattern.Glow m.l m.b m.g m.P m.i (m.loc x) := by
  refine ((s.pattern r.left.left).at_z _
    ((s.loc_small r).mono fun a => a.trans (by norm_num [Way.L]))).far ?_
  have d : Ev (0.99 * radius y ≤ radius (m.loc x)) := by
    filter_upwards [r,s.weather] with _ r w
    rw [w.loc r]; exact ((w.radar r.1.1).back.ratio _).1
  unfold Bright at l; unfold Far
  ugrow [l,d,m.k.K_pos,m.log_big,m.k.log_pos]

lemma hush (r : Ev (m.Put x y)) (l : Ev (m.Bright y)) (n : Ev (¬m.Busy x)) :
    Ev (m.A =ᶠ[𝓝 x] 0) := by
  have h : Ev (¬Active m.site m.b (m.chart (m.loc x))) := by
    filter_upwards [r,s.weather,n] with _ r w n
    rw [w.chart r]; exact mt (w.box_busy r) n
  exact filter_all _ => by rw [← ¡(s.chart_eq r)]; exact ¡((s.lamp r l).quiet h)

lemma raw (f : Ev (x ∈ Way.field)) : SmoothJetAt m.β 1 m.raw x :=
  (s.bounds.raw _ f).mono_budget m.l.level_le_sub

lemma box_drift (r : Ev (m.Put x y)) :
    (m.boxScope x).SJ (m.k.a^2) (fun a => m.g a - m.raw a) :=
  s.bounds.core _ _ (s.has.and (r.left.left.and
    ((s.loc_small r).mono fun d => d.trans (by norm_num [Way.L]))))

lemma bay_g (r : Ev (m.Put x y)) : ‖m.g x‖ ≲[m.β] 1 := by
  vgrow! [(s.box_center r).val (s.box_drift r),(s.raw (s.bay_field r)).val,s.price.info]

lemma bay_eik (r : Ev (m.Put x y)) (l : Ev (m.Bright y)) (p : Ev (m.Lane x)) :
    pairG (m.g x) (grad m.Φ x) (grad m.Φ x) ≲[m.β] m.k.a^2 / (m.k.K*m.R x) := by
  have h : Ev (Aperture m.site m.b (m.chart (m.loc x))) :=
    filter_all _ => by rw [¡(s.chart_eq r)]; exact lane_aperture ¡p
  have b := s.lamp r l
  obtain ⟨j,e⟩ := bool_select (m.sign x)
  apply via
    (show Ev (_ = symb (m.g (m.chart (m.loc x)))
      (grad (m.P.φ m.i j) (m.chart (m.loc x)))) from ?_)
  · exact (b.eik j).trans (by ugrow [s.bay r])
  · filter_upwards [s.chart_eq r,e,b.branch h] with _ q e g
    change m.Φ =ᶠ[𝓝 (m.chart (m.loc x))] m.P.φ m.i (m.sign (m.chart (m.loc x))) at g
    rw [q,e] at g
    have d : grad m.Φ x = grad (m.P.φ m.i j) x := funext fun _ => g.pd_eq
    rw [symb_eq,q,d]

theorem surface {c : m.Scope} (p : Ev (m.Lane x)) (d : m.Deep x) (u : m.Seat x c)
    (cf : c.SJ 1 m.coeff) : m.Surface x c := by
  have t := s.center (ρ := m.R x) u (by ugrow [])
  have f := s.in_field p
  have drift : c.SJ (m.k.a^2) (fun a => m.g a - m.raw a) := by
    rcases u with ⟨g,rfl⟩ | ⟨y,r,rfl⟩
    · exact s.bounds.outer _ (f.and g.right)
    · exact s.box_drift r
  have det : Ev ((m.g x).det < 0) ∧ 1 ≲[m.β] (m.g x).det := by
    have k : Ev ((m.raw x).det < 0) ∧ 1 ≲[m.β] (m.raw x).det :=
      ⟨(s.bounds.rawDet _ f).1.right, (s.bounds.rawDet _ f).2.mono m.l.level_le_sub⟩
    have a := (s.raw f).val
    have b := t.val drift
    have l : ‖m.g x‖ ≲[m.β] 1 := by vgrow! [a,b,s.price.info]
    ugrow [b,s.price.info,det_move l a,k]
  have ray (j) : Ev (formAt m.raw m.key 1 (Damp.sky j) =ᶠ[𝓝 x] 0) :=
    filter_all _ => (¡s.weather).ray ¡(s.own p) j
  rcases u with ⟨g,rfl⟩ | ⟨y,r,rfl⟩
  · have e := (s.canon.edge x f).outer g.right
    have a := e.regular (p.mono lane_aperture)
    refine ⟨drift,t.lift (s.raw f),.of_forall (Reduced.psym_sym _),det.1,det.2,ray,?_,
      a.phase.mono (by ugrow [s.sea_weight g]),a.amp.mono (by ugrow [m.size x]),?_,cf⟩
    · simp only [symb_eq]
      exact a.eik.trans (by ugrow [m.size x])
    · exact fun h => (e.quiet (filter_all _ => mt ((¡s.weather).active_busy ¡p) ¡h)).left
  · have l := s.bright r d
    exact ⟨drift,t.lift (s.raw f),.of_forall (Reduced.psym_sym _),det.1,det.2,ray,
      s.bay_eik r l.1.left p,(s.cone r l.1.left p).2,
      (s.lamp r l.1.left).amp.mono (by ugrow [l.2,s.bay r,m.size x]), s.hush r l.1.left,cf⟩

end Atlas

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission
