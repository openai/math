module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierChock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierPass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierErosion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge

/-!
# Stationary views and yearly accounting

See ADS `rgeo` and `dann`.

* Showing: Glider connectors: spatial arguments
* Season: Station and day calculations for the glider layer
* Revue: Glider connector score properties
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Glacier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Chill KSolve

/-!
# Showing: Glider connectors: spatial arguments

Conveniences at one snapshot: reading off scores and clearances,
moving toward the hinge.
-/

section
open ZoomCalc T.Glide Stage Silo

open ZoomCalc.Cart (size)
open Geod

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Zoom]

/-- Background facts in one snapshot. -/
structure Showing (h : Hall K) (w : D.Dial K) (g : Background K) : Prop
    extends Spray h w where
  cam : Projects h g (Cinema.camera.move h g)
  sensor : (Cinema.camera.sensor h).Good h
  rules : ViewRules h
  circuit : ∃ dw, ∀ m e, Circuit h m (Table.of h m) e dw
  calm : ∀ x, |h.level x| ≤ 2000 * w.Hdiam → g x = h.ann.gCart x
  lifts : Lifts (Cinema.camera.move h g).fwd

section
variable (h : Hall K) (g : Background K)

abbrev act := (Cinema.camera.move h g).fwd

/-- Level read in the viewer. -/
def pen (x : K4) : K :=
  h.level (reverseMap h g x)

/-- Positive where the eye can see into the leg. -/
def flap (k : Leg) (x : K4) : K :=
  (Cinema.camera.sensor h).edge k (reverseMap h g x)

end

namespace Showing
variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

theorem rd_act (x) : reverseMap h g (act h g x) = x :=
  r.cam.left _

theorem act_rd (x) : act h g (reverseMap h g x) = x :=
  r.cam.right _

theorem rd (v) : reverseMap h g (observed h g v) = v.cart h.ann :=
  r.rd_act _

theorem read {v} (hv : View.Span h v) :
    pen h g (observed h g v) = v.x ∧ flap h g v.leg (observed h g v) = v.margin h.ann := by
  rw [pen,flap,r.rd]
  exact ⟨r.rules.level hv,r.sensor.reads hv⟩

theorem find {x k} (hx : |pen h g x| ≤ 2 * tip h) (hm : 0 < flap h g k x) :
    ∃ v : View, v.Span h ∧ v.leg = k ∧ observed h g v = x := by
  obtain ⟨v,hv,hk,ev⟩ := r.sensor.finds hx hm
  refine ⟨v,hv,hk,?_⟩
  exact (congrArg (act h g) ev).trans (r.act_rd x)

theorem leg {u v} (hu : View.Span h u) (hv : View.Span h v)
    (e : observed h g u = observed h g v) : u.leg = v.leg :=
  (r.rules.uniq hu hv (r.cam.left.injective e)).1

theorem pen_shift (x) :
    |h.level x - pen h g x| ≤ h.d ^ s 626 * |pen h g x| := by
  conv_lhs => arg 1; lhs; rw [← r.act_rd x]
  exact r.cam.level _

theorem obs_shift {v} (hv : View.Span h v) :
    |h.level (observed h g v) - v.x| ≤ h.d ^ s 626 * |v.x| := by
  rw [← (r.read hv).1]
  exact r.pen_shift _

theorem obs_drift {v} (hv : View.Span h v) :
    size (observed h g v - v.cart h.ann) ≤ h.d ^ s 626 * |v.x| := by
  rw [← r.rules.level hv]
  exact r.cam.shift _

theorem fixed {x} (hx : |h.level x| ≤ 1000 * w.Hdiam) : act h g x = x :=
  r.cam.near (by chill r.frost [hx]) r.calm

theorem reverse_fixed {x} (hx : |h.level x| ≤ 1000 * w.Hdiam) :
    reverseMap h g x = x := by
  conv_lhs => rw [← r.fixed hx]
  exact r.rd_act x

theorem obs_fixed {v} (hv : View.Span h v) (hx : |v.x| ≤ 1000 * w.Hdiam) :
    observed h g v = v.cart h.ann := by
  exact r.fixed ((r.rules.level hv).symm ▸ hx)

theorem rd_observation {v} (hv : View.Span h v)
    (hx : |h.level (observed h g v)| ≤ 1000 * w.Hdiam) :
    observed h g v = v.cart h.ann ∧ h.level (observed h g v) = v.x := by
  have e := (r.reverse_fixed hx).symm.trans (r.rd v)
  exact ⟨e, (congrArg h.level e).trans (r.rules.level hv)⟩

theorem score {v} (hv : View.Span h v) :
    pointsAt h w g v.leg (observed h g v) =
      min 30 (max (-70) (min (depth h w v.x) ((v.margin h.ann - gap h) / w.Δ))) := by
  rw [pointsAt,points,r.rd,r.rules.level hv,r.sensor.reads hv]

theorem find_point {k x} (hs : -70 < pointsAt h w g k x) :
    ∃ v : View, v.Good h ∧ v.leg = k ∧ observed h g v = x := by
  change -70 < min 30 (max (-70) (min (depth h w (pen h g x))
    ((flap h g k x - gap h) / w.Δ))) at hs
  have b : |pen h g x| ≤ 2 * tip h ∧ 0.8 * gap h ≤ flap h g k x := by
    chill! r.frost [hs]
  obtain ⟨v,hv,rfl,rfl⟩ := r.find (k := k) b.1 (by chill! r.frost [b.2])
  exact ⟨v,⟨hv.1, b.2.trans_eq (r.read hv).2⟩,rfl,rfl⟩

open ZoomCalc.BigZ
variable [GenericTheory]

theorem bi (x y) : size (act h g x - act h g y) ≤ 1.01 * size (x-y) ∧
    size (x-y) ≤ 1.01 * size (act h g x - act h g y) := by
  have := abs_size_sub_size_le (act h g x - act h g y) (x-y)
  rw [sub_sub_sub_comm _ (act h g y)] at this
  chill r.frost [this.trans (r.cam.lip _ _), Cart.size_nonneg (x-y)]

theorem reverse_lip (x y) :
    size (reverseMap h g x - reverseMap h g y) ≤ 1.01 * size (x-y) := by
  have := (r.bi (reverseMap h g x) (reverseMap h g y)).2
  rwa [r.act_rd,r.act_rd] at this

end Showing

/-- Movement in direction of propagation: first point comes from
an angle to the aft of the second's. -/
def Behind (h : Hall K) (g : Background K) (x y : K4) : Prop :=
  ∃ a b : View, a.Good h ∧ b.Good h ∧ a.leg = b.leg ∧ 0 ≤ a.x ∧ a.x = b.x ∧
    a.Y ∈ b.aft h ∧ observed h g a = x ∧ observed h g b = y

namespace Showing
variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

def StillZone (h : Hall K) (g : Background K) (R : K) : Prop :=
  0 < R ∧ ∀ x, |h.level x| ≤ 2 * R → g x = h.ann.gCart x

theorem zone : StillZone h g (1000 * w.Hdiam) :=
  ⟨by chill r.frost [],fun x hx => r.calm _ (by chill r.frost [hx])⟩

variable {R : K} (z : StillZone h g R)

include z

theorem still {v} (hv : View.Span h v) (hx : 0 ≤ v.x)
    (hz : v.x ≤ R ∨ h.level (observed h g v) ≤ R) :
    observed h g v = v.cart h.ann ∧ h.level (observed h g v) = v.x := by
  have ht : |v.x| < 2 * R := by chill r.frost [hx,hz,r.obs_shift hv,z.1]
  have e : observed h g v = v.cart h.ann :=
    r.cam.near ((r.rules.level hv).symm ▸ ht) z.2
  exact ⟨e,(congrArg h.level e).trans (r.rules.level hv)⟩

theorem level_behind {x y} (m : Behind h g x y) :
    h.level x = h.level y ∨ (R < h.level x ∧ R < h.level y) := by
  obtain ⟨a,b,ha',hb',-,hx,e,-,rfl,rfl⟩ := m
  have ha := r.span ha'
  have hb := r.span hb'
  by_cases h₁ : a.x ≤ R
  · left
    exact (r.still z ha hx (.inl h₁)).2.trans (e.trans
      (r.still z hb (e ▸ hx) (.inl (e ▸ h₁))).2.symm)
  · right
    exact ⟨lt_of_not_ge fun h => h₁ ((r.still z ha hx (.inr h)).2.symm.trans_le h),
      lt_of_not_ge fun h => h₁ (e.trans_le
        ((r.still z hb (e ▸ hx) (.inr h)).2.symm.trans_le h))⟩

theorem admit_behind {w'} (r' : Spray h w') {x y} (m : Behind h g x y)
    (hy : h.level y ≤ R) {j} (hj : -1000 ≤ j) (ny : ¬w'.Admit h.ann j y) :
    ¬w'.Admit h.ann j x := by
  obtain ⟨a,b,ha',hb',-,hx,e,hy',rfl,rfl⟩ := m
  have ha := r.span ha'
  have hb := r.span hb'
  obtain ⟨ey,eb⟩ := r.still z hb (e ▸ hx) (.inr hy)
  obtain ⟨ex,-⟩ := r.still z ha hx (.inl ((e.trans eb.symm).trans_le hy))
  rw [ey,r'.admit hb.1] at ny
  rw [ex,r'.admit ha.1]
  exact r'.ap_aft hb hy' hj ny

end Showing

namespace Showing
variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

theorem envelope_moor {v k} (ev : Viewer.Envelope h w k v) : Moor h w v :=
  ⟨ev.good,
    (show (-6 : K) ≤ -4.1 by norm_num).trans ev.depth,
    le_trans (by chill r.frost []) ev.margin⟩

theorem moor_level {v} (mv : Moor h w v) :
    0.99 * w.a ≤ h.level (observed h g v) ∧ h.level (observed h g v) ≤ 2 * tip h := by
  chill! r.frost [mv.depth,r.obs_shift (r.span mv.good)]

theorem envelope_level {v k} (ev : Viewer.Envelope h w k v) :
    0.995 * w.a ≤ h.level (observed h g v) := by
  chill r.frost [(r.envelope ev).1,r.obs_shift (r.span ev.good)]

theorem shortened {v k} (ev : Viewer.Envelope h w k v)
    (hc : -9 ≤ v.clear h w)
    (hx : h.level (observed h g v) ≤ 0.2 * w.Hdiam) {j} (hj : 445 ≤ j) :
    ¬w.Admit h.ann j (observed h g v) := by
  have span := r.span ev.good
  obtain ⟨e,ex⟩ := r.rd_observation span (by chill r.frost [r.envelope_level ev,hx])
  rw [e,r.admit span.1]
  exact r.not_ap span.2.le (by chill r.frost [hx,ex]) hc hj

end Showing

/-- Possibly ending (or already near a mouth): includes the actual
shortening taper as well as some other points with poor clearance. -/
def Frays (h : Hall K) (w : D.Dial K) (v : View) : Prop :=
  v.margin h.ann ≤ max (2 * gap h) (gapAt h w v.x)

namespace Showing
variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

variable {v : View}

theorem frays {v} (hc : View.clear h w v ≤ 0) : Frays h w v :=
  le_trans (by chill! r.frost [hc]) (le_max_right ..)

theorem frays_gap (f : Frays h w v) (hx : 0.30 * w.Hdiam ≤ v.x) :
    v.margin h.ann ≤ 2 * gap h :=
  le_trans f (max_le le_rfl (by rw [r.gap_big hx]; chill! r.frost []))

theorem frays_low (f : Frays h w v) (span : v.Span h)
    (hx : |h.level (observed h g v)| ≤ 1000 * w.Hdiam) :
    w.Admit h.ann 430 (observed h g v) := by
  rw [(r.rd_observation span hx).1,r.admit span.1]
  refine r.ap_of_le span.2.le (le_trans f (max_le ?_ ?_))
  · exact le_trans (by chill! r.frost []) (r.edge_lo _ (by norm_num))
  · exact (r.gap_room _).2.trans (by chill! r.frost [])

theorem frays_zone {R} (z : StillZone h g R) {w'} (r' : Spray h w')
    (f : Frays h w v) (span : v.Span h) (hx : 0 ≤ v.x)
    (hz : h.level (observed h g v) ≤ R)
    (hd : 0.30 * w.Hdiam ≤ h.level (observed h g v)) :
    w'.Admit h.ann 430 (observed h g v) := by
  obtain ⟨e,ex⟩ := r.still z span hx (.inr hz)
  rw [e,r'.admit span.1]
  refine r'.ap_of_le span.2.le ((r.frays_gap f (hd.trans_eq ex)).trans ?_)
  exact le_trans (by chill! r.frost []) (r'.edge_lo _ (by norm_num))

end Showing

/-! ## Lamps -/

open DSL (Coord Launch)

structure Lit (h : Hall K) (w : D.Dial K) (g : Background K)
    (j : Year.Color) (e : Bool) (k : Crop) (l : Lantern) (d : Drum) : Prop
    extends Showing h w g where
  lights : Lights h w g j e k l d

namespace Lit

variable {h : Hall K} {w : D.Dial K} {g : Background K}
variable {j : Year.Color} {e : Bool} {k : Crop} {l : Lantern} {d : Drum}
variable (r : Lit h w g j e k l d)
include r

local notation "frame" => d.frame h j e

theorem moor {c} (hc : l.Shows c) : Moor h w (frame c) :=
  r.envelope_moor (r.lights.shows hc).1

theorem floor {c} (hc : l.Shows c) : 0.995 * w.a ≤ h.level (l.pos c) :=
  (r.lights.shows hc).2 ▸ r.envelope_level (r.lights.shows hc).1

theorem frays_of_canvas {c} (hs : 0 < l.shine c.1) (ht : l.canvas c ≠ 1) :
    Frays h w (frame c) :=
  r.frays (le_of_not_ge (fun he => ht (r.lights.peak hs he)))

theorem canvas_low {c} (hc : l.Shows c) (hs : 0 < l.shine c.1)
    (hz : h.level (l.pos c) ≤ 100 * w.Hdiam)
    (na : ¬w.Admit h.ann 430 (l.pos c)) : l.canvas c = 1 := by
  obtain ⟨ev,eo⟩ := r.lights.shows hc
  rw [← eo] at hz na
  by_contra ht
  exact na (r.frays_low (r.frays_of_canvas hs ht) (r.span ev.good)
    (by chill r.frost [hz,r.envelope_level ev]))

theorem canvas_zone {R} (z : Showing.StillZone h g R) {w'} (r' : Spray h w')
    {c} (hc : l.Shows c) (hs : 0 < l.shine c.1)
    (hz : h.level (l.pos c) ≤ R)
    (hd : 0.34 * w.Hdiam ≤ h.level (l.pos c))
    (na : ¬w'.Admit h.ann 430 (l.pos c)) : l.canvas c = 1 := by
  obtain ⟨ev,eo⟩ := r.lights.shows hc
  rw [← eo] at hz hd na
  by_contra ht
  exact na (r.frays_zone z r' (r.frays_of_canvas hs ht) (r.span ev.good)
    (by chill r.frost [(r.envelope ev).1]) hz (by chill r.frost [hd]))

theorem short_light {c} (hc : 0 < l.light c)
    (hz : h.level (l.pos c) ≤ 0.2 * w.Hdiam) {j} (hj : 445 ≤ j) :
    ¬w.Admit h.ann j (l.pos c) := by
  obtain ⟨ev,eo⟩ := r.lights.shows (.inl hc)
  rw [← eo] at hz ⊢
  exact r.shortened ev (le_trans (by norm_num) (r.lights.short hc)) hz hj

theorem short_haze {c} (hc : 0 < l.haze true c)
    (hz : h.level (l.pos c) ≤ 0.2 * w.Hdiam) :
    ¬w.Admit h.ann 445 (l.pos c) := by
  obtain ⟨ev,eo⟩ := r.lights.shows (.inr (.inr ⟨_,hc⟩))
  rw [← eo] at hz ⊢
  exact r.shortened ev (r.lights.near hc) hz le_rfl

theorem avoids {c} (hc : 0 < l.light c)
    (ad : w.Admit h.ann 810 (l.pos c)) :
    5 * w.W < h.level (l.pos c) := by
  apply lt_of_not_ge
  intro hz
  exact r.short_light hc (by chill r.frost [hz]) (by norm_num) ad

end Lit

/-! ## Tracing a lamp -/

section
variable (h : Hall K) (j : Year.Color) (e : Bool) (d : Drum)

/-- Slope in the Y coordinate. -/
def speed (l : Launch K) : K :=
  h.ann.a * Wing.sign e * d.gain (level h.ann l)

omit [Cinema] in
theorem angle (l : Launch K) (t : K) :
    (d.frame h j e (l,t)).Y =
      h.ann.a * ((model j).leg e).hinge + speed h e d l * t := by
  unfold speed
  rw [mul_assoc, mul_assoc, ← mul_add]
  rfl

end

namespace Lit
variable {h : Hall K} {w : D.Dial K} {g : Background K}
variable {j : Year.Color} {e : Bool} {k : Crop} {l : Lantern} {d : Drum}
variable (r : Lit h w g j e k l d)
include r

local notation "frame" => d.frame h j e

theorem speed_abs (b : Launch K) :
    0.9 * h.ann.a ≤ |speed h e d b| ∧ |speed h e d b| ≤ 1.1 * h.ann.a := by
  obtain ⟨lo,hi⟩ := r.lights.gain (level h.ann b)
  have : |(Wing.sign e : K)| = 1 := by cases e <;> norm_num [Wing.sign]
  rw [speed,abs_mul,abs_mul,this,mul_one,abs_of_pos r.quarter.scale]
  ksolve [lo,hi,r.quarter.scale]

theorem bend {c} (hc : (frame c).Span h) (t : K) :
    frame (c.1,t) = (frame c).bend h.ann (frame (c.1,t)).Y := by
  obtain ⟨_,rc⟩ := r.circuit
  exact (rc (model j) e).bend (a := scaleTime h d.gain c) hc
    (scaleTime h d.gain (c.1,t)).2

theorem aft {b s t}
    (dir : (s ≤ t ∧ 0 < l.minus (b,s)) ∨ (t ≤ s ∧ 0 < l.plus (b,s))) :
    (frame (b,s)).Y ∈ (frame (b,t)).aft h := by
  unfold View.aft
  rw [angle,angle]
  apply sweep (d := w.Δ)
  · ksolve [(r.speed_abs b).2,r.a.2]
  · chill r.frost []
  · chill! r.frost []
  · exact dir.imp
      (fun ⟨h,m⟩ => ⟨h,r.lights.minus (.inl m)⟩)
      (fun ⟨h,m⟩ => ⟨h,r.lights.plus (.inl m)⟩)

omit [Cinema] r in
theorem x_frame (c) : (frame c).x = level h.ann c.1 := rfl

omit [Cinema] r in
theorem leg_frame (c) : (frame c).leg = (model j).leg e := rfl

theorem behind {b s t} (hs : 0 < l.light (b,s)) (ht : 0 < l.light (b,t))
    (dir : (s ≤ t ∧ 0 < l.minus (b,s)) ∨ (t ≤ s ∧ 0 < l.plus (b,s))) :
    Behind h g (l.pos (b,s)) (l.pos (b,t)) := by
  obtain ⟨us,es⟩ := r.lights.shows (.inl hs)
  obtain ⟨ut,et⟩ := r.lights.shows (.inl ht)
  exact ⟨frame (b,s),frame (b,t),us.good,ut.good,by rw [leg_frame,leg_frame],
    le_trans (by chill r.frost []) (r.envelope us).1,
    by rw [x_frame,x_frame],r.aft dir,es,et⟩

end Lit

end

/-!
# Season: Station and day calculations for the glider layer

We collect some estimates for the environment, the viewing coordinates,
and their behavior in a snapshot, at a change of year, etc. We also derive
the geometric movement rules near the mouths.
-/

section
open ZoomCalc T.Glide Stage Silo

open ZoomCalc.Cart (size)
open Geod
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
variable [Aperture] [Vista] [Bell] [Rider]

/-! ## Recover background estimates -/

section Foundation
variable [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]
variable [Forecast.Ready] [KinematicsTheory]

theorem chock : Chock where
  event hp hb := by
    have frost := Chill.event hp hb
    rw [hb.hall] at frost ⊢
    have t := hp.depot
    obtain ⟨_,e⟩ := t.echo
    have hd := season.one.trans t.d_eq.symm
    have u : KSolve.Dial _ season.pow :=
      ⟨season.add,season.pos,season.anti,hd,frost.half.2⟩
    refine {
      frost := frost
      rg := ⟨_,e.regular⟩
      orient := e.position.orient.trans (ite_eq_left rfl)
      coarse := ?_
      kin := ?_
      vel := ?_
      short := t.short
      region := fun hx => t.main_tiny' hx
    }
    · convert e.coarse using 1
      change _ = major season
      unfold major
      ksolve (dial := u) []
    · rw [← hd]
      exact KinematicsTheory.kinematics e t.mag (hd.trans_le frost.half.2)
    · intro q hq
      refine (e.slim.vel hq).trans ?_
      refine ((le_div_iff₀ frost.half.1).mpr t.cap).trans ?_
      exact one_div_le_one_div_of_le (pow_pos frost.half.1 _)
        (pow_le_of_le_one frost.half.1.le (frost.half.2.trans (by norm_num))
          (s_pos (by decide)).ne')
  calm hp hb v x := by
    have f := Chill.event hp hb
    rw [hb.hall] at f ⊢
    intro hx
    rename_i p i b w
    by_cases ha : b.slip.age = 0
    · exact hb.wide ha v x (by chill f [hx])
    -- Compare Passport.H_near; here using the chilled gap between Hdiam² and W.
    have t : Calendar.Stamp (-b.slip.old) b.slip.oldX := by
      rw [hb.edition.slip]
      exact Calendar.Tag.mon _
    refine hb.near v x (le_trans hx (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    have tc := (t.pow 10).inv
    apply le_of_sq_le_sq _ tc.pos.le
    refine le_trans (b := b.slip.dial.W) (by chill f []) ?_
    refine ((Calendar.Tag.mon b.slip.dialPrices.W).lt (tc.pow 2) ?_).le
    have : 0 < b.slip.old := by rw [hb.edition.slip]; exact Desk.xw_pos _
    rw [Slip.dialPrices,show (b.slip.age == 0) = false by simpa using ha]
    change _ < D.Depth.W b.slip.old
    eprice [this]
  regular hp := hp.depot.echo.choose_spec.regular

end Foundation

/-! ## Using the camera

For an event we can now get the single-view estimates, and additionally
joint statements on the inverse, and the actual sleeve formulas.
-/

variable [FlightTheory] [Cinema] [PiecerAll]

structure Screen [Zoom] (h : Hall K) (b : Brochure) : Prop extends Spray h b.slip.dial where
  hall : b.hall = h
  view (v) : Showing h b.slip.dial (b.nom v)
  lifts : Lifts (fun x : K × K4 => reverseMap h (b.nom x.1) x.2)
  s_size : 0 < h.s ∧ h.s ≤ 1
  seats : Seating b

section
variable [Show]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

namespace Plates
omit [Rider]

variable {p : Province} {i : ℤ} {b : Brochure} {w : ℝ}

theorem stock (r : Screenings p) (hb : Event p i b w) :
    Filmstock ⟨i,b,w⟩ :=
  r.film hb

theorem years (r : Screenings p) (hb : Event p i b w) :
    Palace b.hall Calendar.dw := hb.hall.symm ▸ r.palace

theorem reel (r : Screenings p) (hb : Event p i b w) (v) {t}
    (hf : 100 * fare Calendar.dw ≤ t) (hw : w ≤ t) :
    Reel b.hall Calendar.dw t (b.nom v) :=
  (stock r hb).reel v hf hw

theorem studio (r : Screenings p) (hb : Event p i b w) :
    Studio b.hall Calendar.dw Cinema.camera :=
  Cinema.plays (years r hb).camera

theorem seating (r : Screenings p) (hb : Event p i b w) :
    Seating b :=
  r.seating (s := ⟨i,b,w⟩) hb

theorem project (r : Screenings p) (hb : Event p i b w)
    (ss : 0 < b.hall.s ∧ b.hall.s ≤ 1)
    (spray : Spray b.hall b.slip.dial)
    (calm : ∀ v x, |b.hall.level x| ≤ 2000 * b.slip.dial.Hdiam →
      b.nom v x = b.hall.ann.gCart x) :
    Screen b.hall b where
  s_size := ss
  toSpray := spray
  hall := rfl
  seats := seating r hb
  lifts := (stock r hb).lifts
  view v :=
    let c := studio r hb
    let rv := reel r hb v (le_max_left _ _) (le_max_right _ _)
    { toSpray := spray
      cam := c.projects rv
      sensor := c.sensor
      rules := c.rules
      circuit := ⟨_,c.circuit rv⟩
      calm := calm v
      lifts := (stock r hb).fwd.comp ((LiftsOn.const v).pair LiftsOn.id) (by simp [Set.MapsTo]) }

end Plates
end

variable [Show] [Cellar] [Chock]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} (hp : p.OK)
include hp

theorem screen {i b w} (hb : Event p i b w) : Screen b.hall b := by
  refine Plates.project (Cellar.screens hp) hb ?_ (Chock.event hp hb) ?_
  · rw [hb.hall]
    exact ⟨hp.conditions.coins.s.pos,hp.conditions.s_le_one⟩
  intro v x hx
  exact Chock.calm hp hb v x (by chill (Chock.event hp hb).frost [hx])

theorem lit {a : Take} (ha : a.Valid p) (ra : a.role = .fly) (e v) :
    Lit a.b.hall a.b.slip.dial (a.b.nom v) a.color e a.crop
      (lamp (a.half e v)) (drum a) := by
  obtain ⟨_,_,hb⟩ := ha.event
  exact ⟨(screen hp hb).view v,((Cellar.screens hp).seen ha ra).lights e v⟩

end

/-! ## Erosion tickets -/

theorem smock : Smock where
  dark hp ha ra e v _ hh := fun hz =>
    (lit hp ha ra e v).short_haze hh hz

section
variable [Film]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} (hp : p.OK) {a : Take} (ha : a.Valid p) (ra : a.role = .fly)
include hp ha ra

theorem swoop {e v x y} (h : D.Geo.Swoop ((a.stave v).wing e) x y) :
    Behind a.b.hall (a.b.nom v) x y := by
  obtain ⟨b,s,t,hs,ht,rfl,rfl,dir⟩ := h
  change 0 < (a.half e v).light (b,s) at hs
  have c := Film.clean hp ha
  rw [c.minus hs,c.plus hs] at dir
  exact (lit hp ha ra e v).behind hs ht dir

theorem tide (e v) :
    Tide a.b.hall.ann a.b.slip.dial ((a.stave v).wing e) := by
  have r := lit hp ha ra e v
  have z : Showing.StillZone a.b.hall (a.b.nom v) (200 * a.b.slip.dial.Hdiam) :=
    ⟨by chill r.frost [], fun x hx => r.calm x (by chill r.frost [hx])⟩
  constructor
  · intro c hc
    refine le_trans (b := 0.995 * a.b.slip.dial.a) (by chill r.frost []) ?_
    exact r.floor (.inl hc)
  · intro x y h
    exact (r.level_behind z (swoop hp ha ra h)).imp_right
      (fun ⟨h,g⟩ => ⟨h.le,g.le⟩)
  · intro x y j h hy hj _
    exact r.admit_behind z r.toSpray (swoop hp ha ra h)
      (le_trans hy (by chill r.frost [])) hj
  · intro c hc
    exact r.canvas_low (.inl hc)

theorem high_tide (v) :
    HighTide a.b v (a.stave v)
      (fun d => ∃ y : Stagebill, y.OK p ∧ y.b.slip.dial = d) := by
  constructor
  · intro e; exact tide hp ha ra e v
  · intro e c hc; exact (lit hp ha ra e v).floor (.inl hc)
  · intro x hx
    obtain ⟨e,c,rfl,h⟩ := (Film.clean hp ha).flag_sail hx
    exact (lit hp ha ra e v).floor (.inr (.inl h))
  · rintro R hR cal _ ⟨y,hy,rfl⟩ e
    have sd := Chock.event hp hy
    obtain ⟨_,_,ea⟩ := ha.event
    rw [hy.hall,← ea.hall] at sd
    have r := lit hp ha ra e v
    have z : Showing.StillZone a.b.hall (a.b.nom v) R := ⟨hR,cal⟩
    exact ⟨⟨fun s => r.level_behind z (swoop hp ha ra s),
      fun s hy' hj _ => r.admit_behind z sd (swoop hp ha ra s) hy' hj⟩,
      fun c hc => r.canvas_zone z sd (.inl hc)⟩
  · intro e c
    exact (lit hp ha ra e v).avoids

end

theorem erosion [Film] [Press] [Head] [Harmony] : Erosion := by
  constructor
  intro _ _ _ _ p y hp hy v k i h r
  obtain ⟨a,plays,e,rfl,-,rfl⟩ := take_exists y.b k false h
  have ha : a.Valid p := ⟨plays,y.i,y.w,e.symm ▸ hy⟩
  have ra : a.role = .fly := by
    change a.role.rank = 4 at r
    revert r
    cases a.role <;> decide
  rw [← e,a.press_stave]
  exact high_tide hp ha ra v

end

section
open ZoomCalc T.Glide Geod Stage Silo ZoomCalc.BigZ
open ZoomCalc.Cart (size)

/-! ## Comparing views -/

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [PiecerAll]

namespace Screen

variable [Zoom] {h : Hall K} {b : Brochure} (r : Screen h b)
include r

theorem radius {x} (hx : h.level x ≤ 2 * h.d ^ s 603) :
    |Hall.radius x - 3| ≤ 1e-2 := by
  have e : Hall.radius x - 3 = h.R x * h.s :=
    (div_mul_cancel₀ _ r.s_size.1.ne').symm
  rw [e]
  ksolve [(r.region hx).1,r.s_size]

variable [GenericTheory]

theorem neighbor {g g' ε} (he : 0 ≤ ε) (jet : Round.jetClose g g' ε) :
    Neighbor h g g' ε := by
  refine ⟨he,?_⟩
  intro x hx
  have hd : x ∈ Round.band := r.radius (by chill! r.frost [hx])
  refine ⟨jet x hd 0 (by decide) 0 (Cart.size_zero.trans_le zero_le_one), ?_⟩
  intro v hv
  exact jet x hd 1 (by decide) (fun _ => v) (size_pi_le zero_le_one (fun _ => hv))

theorem floe
    (neigh : ∀ v v', Neighbor h (b.nom v) (b.nom v') (h.d ^ s 649 * min 1 |v'-v|))
    (sway : ∀ v v' x,
      size (reverseMap h (b.nom v) x - reverseMap h (b.nom v') x) ≤
        h.d ^ s 648 * min 1 |v'-v|) :
    Floe h b.nom := by
  refine ⟨neigh, fun v => (r.view v).reverse_lip, sway, ?_⟩
  intro v v' u y hx hy
  have hs := sway v v' (observed h (b.nom v) u)
  rw [(r.view v).rd,size_sub_rev] at hs
  have err : size (reverseMap h (b.nom v') y - h.ann.pocketChart u.q) ≤
      1.01 * size (y - observed h (b.nom v) u) + h.d ^ s 648 * min 1 |v'-v| :=
    (size_sub_le_size_sub_add_size_sub ..).trans
      (add_le_add ((r.view v').reverse_lip ..) hs)
  obtain ⟨q,-,eq,fee⟩ := r.kin.lift
    (show |u.q 2| ≤ _ by chill! r.frost [hx])
    (err.trans (by chill r.frost [hy]))
  refine ⟨⟨u.leg,q⟩,rfl,?_,fee.trans ?_⟩
  · exact (congrArg (act h _) eq).trans ((r.view v').act_rd y)
  chill r.frost [err, Cart.size_nonneg (y - observed h (b.nom v) u)]

end Screen

variable [Aperture] [Vista] [Bell] [Rider]
variable [Show] [Cellar] [Chock]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

namespace Frost

variable {p : Province} (hp : p.OK) {i j : ℤ} {b c : Brochure} {w w' : ℝ}
include hp

theorem stage (hb : Event p i b w) : Screen p.hall b :=
  hb.hall ▸ screen hp hb

omit [Chock] in
theorem studio : Studio p.hall Calendar.dw Cinema.camera :=
  Cinema.plays (Cellar.screens hp).palace.camera

omit [Chock] in
theorem reel (hb : Event p i b w) (v) {t}
    (hf : 100 * fare Calendar.dw ≤ t) (hw : w ≤ t) :
    Reel p.hall Calendar.dw t (b.nom v) :=
  hb.hall ▸ Plates.reel (Cellar.screens hp) hb v hf hw

variable [GenericTheory]

theorem compare (hb : Event p i b w) (hc : Event p j c w')
    {v v' ε} (n : Neighbor p.hall (b.nom v) (c.nom v') ε)
    (he : ε ≤ p.hall.d ^ s 645) (x) :
    size (reverseMap p.hall (b.nom v) x - reverseMap p.hall (c.nom v') x) ≤
      1.01 * (toll p.hall * ε) := by
  let t := max (100 * fare Calendar.dw) (max w w')
  let y := reverseMap p.hall (c.nom v') x
  have g := (studio hp).compare
    (reel hp hb v (t := t) (le_max_left ..) (le_max_of_le_right (le_max_left ..)))
    (reel hp hc v' (le_max_left ..) (le_max_of_le_right (le_max_right ..)))
    n he y
  have r := (stage hp hb).view v
  refine (r.bi _ _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [r.act_rd,size_sub_rev]
  have e : act p.hall (c.nom v') y = x := ((stage hp hc).view v').act_rd x
  exact (show size (act p.hall (b.nom v) y - x) ≤ _ by rw [← e]; exact g)

variable [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]

theorem floe (hb : Event p i b w) : Floe p.hall b.nom := by
  have r := stage hp hb
  have n (v v') : Neighbor p.hall (b.nom v) (b.nom v')
      (p.hall.d ^ s 649 * min 1 |v'-v|) := by
    refine r.neighbor (by chill r.frost []) ?_
    rcases le_total 1 |v'-v| with h | h
    · rw [min_eq_left h,mul_one]
      exact hp.depot.jet hb.taut hb.taut _ _
    · rw [min_eq_right h]
      exact hp.depot.jet_sway hb.taut le_rfl h
  apply r.floe n
  intro v v' x
  exact (compare hp hb hb (n v v') (by chill r.frost []) x).trans
    (by chill! r.frost [])

omit [Chock] in
theorem joint (hb : Event p i b w) (x) :
    HolAt (fun x : K × K4 => reverseMap p.hall (b.nom x.1) x.2) x := by
  obtain ⟨d,hd⟩ := exists_price (p.hall.d ^ s 650)⁻¹
  let t := max (100 * fare Calendar.dw) (max w (-d))
  have ht : w ≤ t := le_max_of_le_right (le_max_left ..)
  refine (studio hp).joint (fun v => reel hp hb v (le_max_left ..) ht) (fun y => ?_) x
  refine ⟨hb.nonneg.trans ht,
    (hb.taut.width.hol y).mono (disc_anti ht),fun z _ => ?_⟩
  apply Price.mono (p := d) _ (neg_le.mp (le_max_of_le_right (le_max_right ..)))
  exact Cart.price_size.mp (hd.of_le (Cart.size_nonneg _)
    (hp.depot.coarse hb.taut z.1 z.2 0 (by decide) 0 (Cart.size_zero.trans_le zero_le_one)))

theorem across [Forecast.Ready] {e : Ensemble} (h : e.OK p) (v x) :
    size (reverseMap p.hall (e.y.b.nom v) x - reverseMap p.hall (e.z.b.nom v) x) ≤
      mon (e.y.b.slip.x * e.y.b.slip.page.v 219) := by
  by_cases g : e.pair
  · have f := Chill.ensemble hp h g
    rw [h.y.hall] at f
    obtain ⟨ey,ez,hc⟩ := h.pair g
    have hy := h.y
    have hz := h.z
    rw [Stagebill.OK,ey] at hy
    rw [Stagebill.OK,ez] at hz
    have j := hp.depot.jet_change hy hz hc v
    exact (compare hp h.y h.z
      ((stage hp h.y).neighbor (by chill f []) j)
      (by chill f []) x).trans (by chill! f [])
  · rw [← h.solo (by simp [g]),sub_self, Cart.size_zero]
    exact (mon_pos _).le

end Frost
end

variable [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]

theorem slide [GenericTheory] [Forecast.Ready] : Slide where
  floe hp h := h.hall.symm ▸ Frost.floe hp h
  across hp h := by
    dsimp only
    rw [h.y.hall,h.z.hall]
    exact Frost.across hp h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.chock
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.smock
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.erosion
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.slide

/-!
# Revue: Glider connector score properties

For the relay. Here we check representation, echoes and widths
of the slot scores. In particular we get width into a certain
shoal with a low price (motion of the `awl` scale): there,
the sharp *lower* depth cut is irrelevant.

We also get echo invariance and a width for where to read
the paint depth (when in play).
-/

section
open ZoomCalc T.Glide Stage Silo

open Ultra Rotate Room
open ZoomCalc.Cart (size)
open Geod

/-! ## Preliminary width and echo calculations -/

namespace Revue

variable [Zoom] [GenericTheory] {x y : Pin}

private theorem paid {p : ℝ} {a : K} (ha : Calendar.Stamp p a)
    (q : ℝ) (hq : p * 4 < q) (h : Price q (x-y)) : size (x-y) ≤ a ^ 4 := by
  have hh := ha.pow 4
  rw [Nat.cast_ofNat] at hh
  exact (le_abs_self _).trans ((((Cart.price_size.mpr h).high hq).abs_lt hh.low).le.trans_eq
    (abs_of_pos hh.pos))

variable [Request] [Design] [Forecast] {b : Brochure}

theorem sharp (h : Price (b.slip.x * c 99) (x-y)) : size (x-y) ≤ b.slip.dial.a ^ 4 :=
  paid (Calendar.Tag.mon b.slip.dialPrices.a) _
    (by rw [Chill.A_eq]; eprice [b.slip.pos]) h

theorem fee (h : Price (b.slip.x * c 100) (x-y)) : size (x-y) ≤ b.slip.dial.a ^ 4 :=
  sharp (h.mono (by eprice [b.slip.pos]))

theorem shoal (cut : b.slip.Cut)
    (h : Price b.slip.old (x-y)) : size (x-y) ≤ b.slip.dial.Δ ^ 4 :=
  paid (Calendar.Tag.mon b.slip.dialPrices.Δ) _ (by
    change b.slip.x * D.Dial.room b.slip.oldPage * 4 < _
    rw [cut.rate]
    eprice [cut.old_pos]) h

end Revue

def mode [Zoom] (f : Bool) (i : Iso) : Prop :=
  if f then i = .rev else ∃ t z, i = .az t z

def swap (f : Bool) (k : Leg) : Leg :=
  if f then k.rev else k

theorem swap_twice (f k) : swap f (swap f k) = k := by cases f <;> cases k <;> rfl

section
open scoped Matrix
variable [Zoom]

theorem mode.symm {f i} (h : mode f i) : mode f i.symm := by
  cases f
  · obtain ⟨_,_,rfl⟩ := h
    exact ⟨_,_,Iso.symm_az ..⟩
  · change i = _ at h
    exact h.symm ▸ (Iso.symm_rev : mode true _)

theorem backmatch {i g g'} (h : NomMatch i Set.univ g g') :
    NomMatch i.symm Set.univ g' g := by
  intro x _
  have e := h (Set.mem_univ (i.symm.pos x))
  rw [i.pos_pos_symm] at e
  rw [e, i.m_symm, Matrix.transpose_transpose, ← mul_assoc i.mᵀ,
      ← mul_assoc i.mᵀ, i.orth, one_mul, mul_assoc, i.orth, mul_one]

variable [Request] [Design] [Forecast] {b : Brochure}

theorem tick_nom {v w t} (h : Wallet.Tick b v w t) :
    NomMatch (.az t 0) Set.univ (b.nom v) (b.nom w) := by
  intro x _
  rw [Iso.pos_az_shift,h.nom,Iso.m_az,Iso.azMat_zero,
      one_mul,Matrix.transpose_one,mul_one]

theorem rot_nom (h : Wallet.Still b) (v z) :
    NomMatch (.az 0 z) Set.univ (b.nom v) (b.nom v) := by
  intro x _
  rw [Iso.pos_az_rot,(h.toric ..).axial,Iso.m_az,Iso.azMat_eq_rotM]

theorem rev_nom (h : Wallet.Still b) (v) :
    NomMatch .rev Set.univ (b.nom v) (b.nom v) := by
  intro x _
  rw [Iso.pos_rev,h.rev v x,Iso.m_rev,AxK.revM,Matrix.diagonal_transpose]

end

/-! ## Year geometry -/

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [PiecerAll]

/-- Connector views over one year. -/
structure Revue [Zoom] (b : Brochure) : Prop extends Screen b.hall b where
  floe : Floe b.hall b.nom
  replay (v w) : Replay b.hall (b.nom v) (b.nom w)
  cut : b.slip.Cut

section
variable [Aperture] [Vista] [Bell] [Rider]
variable [Show] [Cellar] [Chock] [Slide]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} (hp : p.OK)
include hp

theorem revue {s : Stagebill} (h : s.OK p) : Revue s.b where
  toScreen := screen hp h
  floe := Slide.floe hp h
  replay v w :=
    let r := Cellar.screens hp
    (Plates.years r h).replay
      (Plates.reel r h v (le_max_left ..) (le_max_right ..))
      (Plates.reel r h w (le_max_left ..) (le_max_right ..))
  cut := by
    rw [h.edition.slip]
    have := hp.compact
    apply Calendar.cut
    rcases h.index with e|e
    · exact e.symm ▸ Calendar.today
    · exact e.symm ▸ Calendar.today.next
end

section
variable [Zoom]

/-- Slot score in one leg. -/
abbrev track (b : Brochure) (k : Leg) (x : Pin) :=
  pointsAt b.hall b.slip.dial (b.nom x.1) k x.2

/-- Stationary depth to use for reading the timing. -/
abbrev inkpot (b : Brochure) (x : Pin) :=
  pen b.hall (b.nom x.1) x.2

namespace Revue
variable {b : Brochure} (r : Revue b)
include r

theorem track_lifts (k) : Lifts (track b k) := r.seats.lifts k
theorem inkpot_lifts : Lifts (inkpot b) :=
  r.kin.level_lifts.comp r.lifts (Set.mapsTo_univ ..)

open ZoomCalc.BigZ

/-! ## Width -/

section
variable [GenericTheory] {x y : Pin}

theorem rd_lip (x y : Pin) :
    size (reverseMap b.hall (b.nom x.1) x.2 - reverseMap b.hall (b.nom y.1) y.2)
      ≤ 2 * size (x - y) := by
  refine ((size_sub_le_size_sub_add_size_sub ..).trans
    (add_le_add (r.floe.rev_lip ..) (r.floe.rev_sway ..))).trans ?_
  rw [abs_sub_comm y.1]
  chill! +size r.frost []

theorem inkpot_lip (x y : Pin) :
    |inkpot b x - inkpot b y| ≤ size (x - y) / b.hall.d ^ s 602 :=
  (r.kin.level_lip ..).trans
    (by chill! r.frost [r.rd_lip x y, Cart.size_nonneg (x-y)])

omit [GenericTheory] in
theorem inkpot_above (hx : Gulf.Shoal b x.2) : b.slip.dial.a * 2 ≤ inkpot b x := by
  change b.slip.dial.a * 2 ≤ pen b.hall _ x.2
  chill r.frost [hx,(r.view x.1).pen_shift x.2]

/-- Width test, also allowing the lower-priced motion away from the lip. -/
abbrev Test (b : Brochure) (x y : Pin) :=
  size (x-y) ≤ b.slip.dial.a ^ 4 ∨
    (size (x-y) ≤ b.slip.dial.Δ ^ 4 ∧ Gulf.Shoal b x.2 ∧ Gulf.Shoal b y.2)

private theorem stamp (hx : Test b x y) (k) :
    |track b k x - track b k y| ≤ b.slip.dial.Δ := by
  let w := b.slip.dial
  let angle := fun z : Pin => flap b.hall (b.nom z.1) k z.2
  have ear :
      |(angle x - gap b.hall) / w.Δ - (angle y - gap b.hall) / w.Δ| ≤ w.Δ := by
    have bd : |angle x - angle y| ≤ w.Δ ^ 2 :=
      ((r.view x.1).sensor.lip k _ _).trans (by chill! r.frost [hx,r.rd_lip x y])
    chill r.frost [bd]
  let d := fun p => (tip b.hall - inkpot b p) / w.Δ - 50
  have tip_bd : |d x - d y| ≤ w.Δ := by unfold d; chill r.frost [r.inkpot_lip x y,hx]
  let u := fun p => 1000 * (inkpot b p / w.a - 1)
  have floor_bd : |u x - u y| ≤ w.Δ ∨ 30 ≤ u x ∧ 30 ≤ u y := by
    unfold u
    rcases hx with h|⟨-,h,g⟩
    · left; chill r.frost [h,r.inkpot_lip x y]
    right; chill r.frost [r.inkpot_above h,r.inkpot_above g]
  suffices ∀ (u u' d d' e e' t : K),
      (|u-u'| ≤ t ∨ 30 ≤ u ∧ 30 ≤ u') → |d-d'| ≤ t → |e-e'| ≤ t →
      |min 30 (max (-70) (min (min u d) e)) - min 30 (max (-70) (min (min u' d') e'))| ≤ t from
    this _ _ _ _ _ _ _ floor_bd tip_bd ear
  intro _ _ _ _ _ _ _ hu hd he
  ksolve [hu,hd,he]

/-- Move and meet the same valuation halo. -/
theorem width (hx : Test b x y) (k) : High 0 (track b k x - track b k y) := by
  have h : High 0 b.slip.dial.Δ :=
    (Price.mon b.slip.dialPrices.Δ).high (by
      eprice [(Chill.delta_bounds r.cut).1,b.slip.pos])
  exact h.of_abs_le ((r.stamp hx k).trans (le_abs_self _))

/-- Read off timing, with more precision in the finer test. -/
theorem beat {d} (hd : Timing b.hall b.slip.dial .full d)
    (h : size (x-y) ≤ b.slip.dial.a ^ 4) (j) :
    High 0 ((d j).beat (inkpot b x) - (d j).beat (inkpot b y)) := by
  have tiny : High 0 b.slip.dial.a :=
    (Price.mon b.slip.dialPrices.a).high (by rw [Chill.A_eq]; eprice [b.slip.pos])
  refine tiny.of_abs_le ?_
  chill r.frost [hd.beat_lip j (inkpot b x) (inkpot b y),r.inkpot_lip x y,h]

end

theorem jacket [GenericTheory] {x y} (h : Wallet.jacket b .fly x y) : Test b y x := by
  rcases h with e | ⟨eq,f,hx,hy⟩
  · exact .inl (sharp e)
  rw [ite_eq_right (by decide)] at f
  have g : Price (Wallet.awl b) (y-x) :=
    Price.pair (show Price _ (y.1-x.1) from by rw [eq,sub_self]; exact .zero) f
  have p : b.slip.old ≤ Wallet.awl b := by
    have cut := r.cut
    rw [Wallet.awl,cut.rate]
    split <;> eprice [cut.old_pos]
  exact .inr ⟨shoal r.cut (g.mono p), by chill r.frost [hy], by chill r.frost [hx]⟩

/-! ## Echoes -/

/-- Whenever the slot is not off we know even *where to read* on
the echo image side. -/
theorem move {f i} (h : mode f i) {v w k x}
    (g : NomMatch i Set.univ (b.nom v) (b.nom w))
    (hs : -70 < track b k (v,x)) :
    track b (swap f k) (w,i.pos x) = track b k (v,x) ∧
    inkpot b (w,i.pos x) = inkpot b (v,x) := by
  obtain ⟨a,ha,rfl,rfl⟩ := (r.view v).find_point hs
  obtain ⟨d,hd,hk,hx,hm,-,he⟩ := (r.replay v w).move f i h g ha
  rw [← he,show swap f a.leg = d.leg from hk.symm]
  constructor
  · change pointsAt _ _ _ d.leg (observed _ _ d) = pointsAt _ _ _ a.leg (observed _ _ a)
    rw [(r.view v).score (r.span ha),(r.view w).score (r.span hd),hx,hm]
  exact ((r.view w).read (r.span hd)).1.trans (hx.trans ((r.view v).read (r.span ha)).1.symm)

theorem echo {f i} (h : mode f i) {v w}
    (g : NomMatch i Set.univ (b.nom v) (b.nom w)) (k x) :
    track b (swap f k) (w,i.pos x) = track b k (v,x) := by
  have lo (k x) : -70 ≤ track b k x := le_min (by norm_num) (le_max_left ..)
  rcases (lo k (v,x)).eq_or_lt with e|lt
  · rcases (lo (swap f k) (w,i.pos x)).eq_or_lt with e'|lt
    · exact e'.symm.trans e
    have := (r.move h.symm (backmatch g) lt).1.symm
    rwa [Iso.pos_symm_pos,swap_twice] at this
  exact (r.move h g lt).1

theorem echo_shift {v w t} (h : Wallet.Tick b v w t) (k x) :
    track b k (w,AxK.shiftT t x) = track b k (v,x) := by
  rw [← Iso.pos_az_shift]
  exact r.echo (f := false) ⟨_,_,rfl⟩ (tick_nom h) k x

theorem echo_inkpot {v w t} (h : Wallet.Tick b v w t) {k x}
    (hs : -70 < track b k (v,x)) :
    inkpot b (w,AxK.shiftT t x) = inkpot b (v,x) := by
  rw [← Iso.pos_az_shift]
  exact (r.move (f := false) ⟨_,_,rfl⟩ (tick_nom h) hs).2

/-! ## Sleeve readout -/

theorem panel (v i P) :
    (Wallet.silk .fly b i v).panel P = .blank :=
  congrArg (fun s => Sleeve.panel s P) (r.seats.formula ..)

theorem val (v i a x) :
    (Wallet.silk .fly b i v).val a x = track b (Leg.get i) (v,x) :=
  congrArg (fun s => Sleeve.val s a x) (r.seats.formula ..)

theorem apron (v i x) :
    (Wallet.silk .fly b i v).apron x = track b (Leg.get i) (v,x) :=
  congrArg (fun s => Sleeve.apron s x) (r.seats.formula ..)

variable [Show] [Fit]

theorem cached (k v x) : Wallet.cached .fly b v x (track b k (v,x)) := by
  refine ⟨k.num,?_,?_⟩
  · rw [Fit.eq,Show.slots]
    exact Finset.mem_range.mpr k.lt
  rw [r.val,Leg.get_num]

theorem well [GenericTheory] (i) : Wallet.Well .fly b i where
  panel P := by
    have e : (fun v => (Wallet.silk .fly b i v).panel P) = fun _ => .blank :=
      funext (fun v => r.panel v i P)
    rw [e]
    exact ⟨fun _ _ => ⟨le_rfl,zero_le_one⟩,fun _ _ => zero_lt_one,
      .const _, .const _, .const _, .const _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  lifts a := by
    simp only [r.val]
    exact r.track_lifts _
  link_panel h := (r.seats.link h i).panel
  link_val h := (r.seats.link h i).val
  minor _ v P x := by
    rw [r.panel]
    exact (by norm_num : (0:K) < 0.3)
  pole h := by contradiction
  echo h a x := by rw [r.val,r.val,r.echo_shift h]
  rot _ still v z x := by
    rw [r.val,← Iso.pos_az_rot,show Leg.get i = swap false (Leg.get i) from rfl,
      r.echo _ (rot_nom still v z)]
    · exact r.cached ..
    exact ⟨_,_,rfl⟩
  rev _ still v x := by
    rw [r.val,← Iso.pos_rev,← swap_twice true (Leg.get i), r.echo _ (rev_nom still v)]
    · exact r.cached ..
    exact rfl
  width h a := by
    rw [r.val,r.val]
    refine (r.width (r.jacket h) (Leg.get i)).of_abs_le ?_
    unfold Wallet.shut
    ksolve []

end Revue
end

variable [Aperture] [Vista] [Bell] [Rider]
variable [Show] [Cellar] [Chock] [Fit] [Slide]

theorem flyKey [GenericTheory] : Wallet.FlyKey where
  well hp h i _ := (revue hp h).well i

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Glacier.flyKey

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Glacier
