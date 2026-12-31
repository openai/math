module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierCapsule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetMarch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.RGeometryGlideCounterPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Fountain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOpens

/-!
# Motion in the glider layer of the relay

See ADS `rgeo` and `dann`.

* Sea: Connector contribution at the mouth
* Wake: Moving on the leg
* Sound: Paths through glider connector reach
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Glacier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Chill KSolve

/-!
# Sea: Connector contribution at the mouth

For ADS rgeo. We consider this layer together with the cap layer,
for footprint protection; here are checks on the connector layer.

* Retirement criterion: when we fray (poor clearance), the position
  is already paid for or well within the short-chord territory.
* Consequently during tapering we needn't worry about erosion of our
  own layer. This also yields some statements for activation (mooring
  and near the tapered ends of the region used in activation).
* The year itself and at a changeover: the width criterion (in the
  next year up to shoal), and a precise movement law involving two
  angles in a particular leg (even for the next year's coverage
  pencils, in relation to today's dial).
* Across the opening depth (lip) of our layer: simple scalar criterion
  for firing a score, with a short-chord exception. And the belt.
-/

section
open ZoomCalc T.Glide Stage Silo

open ZoomCalc.Cart (size)
open Room (Pin)
open Geod Zinc
open D.Geo (AtLeast Lap LapEq)
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

/-! ## Retirement -/

section
variable [Zoom]

/-- The frayed zone. -/
def Ends (h : Hall K) (w : D.Dial K) (g : Background K) (x : K4) : Prop :=
  ∃ a : View, a.Span h ∧ 0 ≤ a.x ∧ Frays h w a ∧ observed h g a = x

variable {h : Hall K} {w : D.Dial K} {g : Background K}

namespace Lit
variable {j : Year.Color} {e : Bool} {k : Crop} {l : Lantern} {d : Drum}
variable (r : Lit h w g j e k l d)
include r

theorem end_taper {c} (hc : 0 < l.light c) (hs : 0 < l.shine c.1)
    (ht : l.canvas c ≤ 0.94) : Ends h w g (l.pos c) := by
  obtain ⟨a,eo⟩ := r.lights.shows (.inl hc)
  exact ⟨d.frame h j e c, r.span a.good, le_trans (by chill r.frost []) (r.envelope a).1,
    r.frays_of_canvas hs ((ht.trans_lt (by norm_num)).ne),eo⟩

end Lit

namespace Showing

variable (r : Showing h w g)
include r

theorem near_end {x} (e : Ends h w g x) (hx : h.level x ≤ 0.6 * w.Hdiam) :
    0 ≤ h.level x ∧ w.Admit h.ann 430 x := by
  obtain ⟨a,s,l,f,rfl⟩ := e
  have lo : 0 ≤ h.level (observed h g a) := by chill r.frost [l,r.obs_shift s]
  exact ⟨lo,r.frays_low f s (by chill r.frost [lo,hx])⟩

theorem cap_end [GenericTheory] {x}
    (e : Ends h w g x) (hx : 0.6 * w.Hdiam ≤ h.level x) :
    Rim.Wet h x := by
  obtain ⟨_,s,-,f,rfl⟩ := e
  exact r.wet_frays s (by chill r.frost [hx]) f

theorem moor_ends {a} (m : Moor h w a) (f : Frays h w a) :
    Ends h w g (observed h g a) :=
  ⟨a,r.span m.good,by chill! r.frost [m.depth], f,rfl⟩

theorem pay_ends {a} (p : Pay h w a) : Ends h w g (observed h g a) :=
  r.moor_ends p.toMoor (le_trans (by chill! r.frost [p.angle_low]) (le_max_left ..))

theorem whole {a} (nf : ¬Frays h w a) :
    2 * gap h ≤ a.margin h.ann ∧ 0 ≤ a.clear h w :=
  ⟨(le_max_left ..).trans (le_of_not_ge nf), le_of_not_ge (fun h => nf (r.frays h))⟩

theorem moor_case {a} (m : Moor h w a) :
    Ends h w g (observed h g a) ∨ -6 ≤ pointsAt h w g a.leg (observed h g a) := by
  by_cases f : Frays h w a
  · exact .inl (r.moor_ends m f)
  right
  rw [r.score (r.span m.good)]
  chill! r.frost [m.depth,(r.whole f).1]

end Showing
end

section
variable [Zoom] [PiecerAll]

theorem Travel.floor {c} (r : Travel c) {x}
    (hx : c.y.hall.level x ≤ 3 * tip c.y.hall) :
    c.y.hall.floor x ≤ 0 ∧ Hall.radius x < 4 := by
  have lo : c.y.hall.level x ≤ 2 * c.y.hall.d ^ s 603 := by chill! (r.frost false) [hx]
  unfold Hall.floor
  ksolve [(r.bottom lo).2,(r.day false).radius lo]

namespace Winter

variable [Iron] [Grain] [Peaks] [GenericTheory]
variable {c : Coupon} (r : Winter c)
include r

/-- Snag buried past the collar (yesterday's coverage,
even when looking at the next day's ends). -/
theorem far_ends {d} {x : Pin}
    (e : Ends c.y.hall (dial c d) (bg c d x.1) x.2) (hx : far c.y.hall x.2) (w) :
    ∃ X : Token, X.Valid ∧ X.rank = 3 ∧ 19 ≤ value c X false w x := by
  unfold far at hx
  exact r.burial (by chill (r.frost false) [hx])
    ((r.view d x.1).cap_end e (by chill (r.frost d) [hx])) w

theorem retire {x v}
    (e : Ends c.y.hall (dial c false) (bg c false v) x) :
    Gulf.buried c.y x ∨
      ∃ X : Token, X.Valid ∧ X.rank = 3 ∧ 19 ≤ value c X false false (v,x) := by
  rcases le_total (c.y.hall.level x) (0.6 * (dial c false).Hdiam) with l|l
  · obtain ⟨a,b⟩ := (r.view false v).near_end e l
    exact .inl ⟨a,l.trans (by change _ ≤ _ * (dial c false).Hdiam; chill (r.frost false) []),b⟩
  exact .inr (r.burial l ((r.view false v).cap_end e l) false)

variable [Loom] [Facia] [HarmonyLoom]

omit [Iron] [GenericTheory] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] r in
theorem salvage_of_value {j a X v x}
    (val : K.real a ≤ value c X false false (v,x))
    (valid : X.Valid) (rank : X.rank ≤ j) (small : K.real a ≤ 20) :
    Gulf.Salvage c.y j a v x := by
  left
  apply AtLeast.of_le
  rw [Gulf.score,HarmonyLoom.loom_eq]
  exact le_through_iff.mpr ⟨small,.inr ⟨X,valid,rank,val⟩⟩

theorem salvage {v x} (e : Ends c.y.hall (dial c false) (bg c false v) x)
    {j} (rank : 3 ≤ j) {a} (ha : K.real a ≤ 19) :
    Gulf.Salvage c.y j a v x := by
  rcases r.retire e with low|⟨X,v,s,h⟩
  · exact .inr low
  exact salvage_of_value (ha.trans h) v (s.trans_le rank) (ha.trans (by norm_num))

theorem salvaged {v x} (e : Ends c.y.hall (dial c false) (bg c false v) x) :
    Gulf.Salvage c.y 3 10 v x :=
  r.salvage e le_rfl (by rw [map_ofNat]; norm_num)

theorem sighted [Show] [Fit] : Sighted c.y where
  moor v {u} m := by
    have g := r.view false v
    obtain ⟨l,h⟩ := g.moor_level m
    obtain ⟨p,q⟩ := r.floor (h.trans (by chill! (r.frost false) []))
    refine ⟨l,p,q,fun {j} rank => ?_⟩
    have a : K.real (-7) ≤ -6 := by rw [map_neg,map_ofNat]; norm_num
    rcases g.moor_case m with e|s
    · exact r.salvage e (by omega) (a.trans (by norm_num))
    refine salvage_of_value ?_ (valid u.leg) rank (a.trans (by norm_num))
    rw [r.value]
    exact a.trans s
  pay v _ m := r.salvaged ((r.view false v).pay_ends m)

end Winter
end

end

section
open ZoomCalc T.Glide Stage Silo
open ZoomCalc.Cart (size)
open Room (Pin)
open Geod Zinc
open D.Geo (AtLeast Lap LapEq)

/-! ## At the lip -/

section
variable [Zoom]

theorem reached_iff {a x : K} (ha : 0 < a) (t : ℝ) :
    Lap (20*a) (Gulf.lip t * (20*a)) x ↔ AtLeast (1000 * (x/a-1)) t := by
  have hp : 0 < 20*a := by ksolve [ha]
  rw [Lap.ratio_iff hp,mul_div_cancel_right₀ _ hp.ne',
    AtLeast.lap_iff,Lap.unit_iff zero_le_one,Lap.unit_iff zero_le_one]
  unfold Gulf.lip
  rw [show x/(20*a) = x/a/20 by rw [div_eq_mul_inv,mul_inv_rev]; ring]
  constructor
  · intro h r hr
    have := h (r/20000) (by positivity)
    rw [map_div₀,map_ofNat] at this
    ksolve [this]
  · intro h r hr
    have := h (r*20000) (by positivity)
    rw [map_mul,map_ofNat] at this
    ksolve [this]

private theorem clip_iff {t} (ht : t ∈ Gulf.rates) (x) :
    AtLeast (min 30 (max (-70) x)) t ↔ AtLeast x t := by
  rw [AtLeast.min_iff,AtLeast.max_iff]
  have hi : AtLeast 30 t := .of_le (le_trans (K.real_strictMono.monotone ht.2)
    (by rw [map_ofNat]; norm_num))
  have lo : ¬AtLeast (-70) t := AtLeast.not_of_lt (t := -11)
    (by rw [map_neg,map_ofNat]; norm_num) (lt_of_lt_of_le (by norm_num) ht.1)
  simp [hi,lo]

end

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

section
variable [Zoom]

namespace Showing

variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

theorem gate_iff {t x} (ht : t ∈ Gulf.rates)
    (hx : h.level x ∈ Set.Icc 0 (0.75 * w.Hdiam)) (k) :
    AtLeast (pointsAt h w g k x) t ↔
      Lap w.lipDiam (Gulf.lip t * w.lipDiam) (h.level x) ∧
      AtLeast ((flap h g k x - gap h) / w.Δ) t := by
  rw [points,clip_iff ht,AtLeast.min_iff,Fly.depth,AtLeast.min_iff,pen,
      r.reverse_fixed (by chill r.frost [hx.1,hx.2]),
      D.Dial.lipDiam,reached_iff (by chill r.frost [])]
  have hi := K.real_strictMono.monotone ht.2
  rw [map_ofNat] at hi
  simp only [AtLeast.of_le (show K.real t ≤ (tip h - h.level x) / w.Δ - 50 by
    chill! r.frost [hx.2,hi]),and_true]

theorem flap_present {t x} (ht : t ∈ Gulf.rates)
    (hx : h.level x ∈ Set.Icc 0 (0.75 * w.Hdiam))
    (dry : ¬w.Admit h.ann 430 x) :
    ∃ k, AtLeast ((flap h g k x - gap h) / w.Δ) t := by
  have rx := r.reverse_fixed (x := x) (by chill r.frost [hx.1,hx.2])
  have lo : pen h g x = h.level x := congrArg h.level rx
  obtain ⟨v,ev,ex,m⟩ := r.wrap (x := x) (by rw [lo]; chill r.frost [hx.1,hx.2])
  rw [lo] at ex
  rw [← ev,r.rd] at rx
  rw [← ev,← rx,r.admit (by rw [← ex]; chill! r.frost [hx.1,hx.2])] at dry
  have a : 2 * gap h < v.margin h.ann :=
    lt_of_not_ge fun g => dry (r.ap_of_le m (g.trans (le_trans (by chill! r.frost [])
      (r.edge_lo _ (by norm_num)))))
  have span : v.Span h :=
    ⟨by rw [← ex]; chill! r.frost [hx.1,hx.2], by chill! r.frost [a]⟩
  refine ⟨v.leg,.of_le ((K.real_strictMono.monotone ht.2).trans ?_)⟩
  rw [map_ofNat,← ev,(r.read span).2]
  chill! r.frost [a]

end Showing

variable [PiecerAll]

theorem Travel.gate [Show] [Fit] {c} (r : Travel c) {a x} (v)
    (ha : a ∈ Gulf.rates)
    (hx : c.y.hall.level x ∈ Set.Icc 0 (0.75 * c.y.slip.dial.Hdiam)) :
    (Gulf.flying c a v x → Gulf.over c.y a x) ∧
    (Gulf.over c.y a x → Gulf.flying c a v x ∨ c.y.slip.dial.Admit c.y.hall.ann 430 x) := by
  have g := r.view false v
  constructor
  · rintro ⟨X,vx,rx,t⟩
    obtain ⟨k,rfl⟩ := flight rx vx
    rw [r.value] at t
    exact ((g.gate_iff ha hx k).mp t).1
  · intro h
    refine or_iff_not_imp_right.mpr fun dry => ?_
    obtain ⟨k,t⟩ := g.flap_present ha hx dry
    refine ⟨mark k,valid k,rfl,?_⟩
    rw [r.value]
    exact (g.gate_iff ha hx k).mpr ⟨h,t⟩

end

/-! ## Coast at a changeover -/

section
variable [Zoom] [PiecerAll]

namespace Travel

variable {q : Coupon} (r : Travel q) {d : Bool} {v : K}
variable (drift : ∀ x, Price (q.y.slip.x * c 180)
  (reverseMap q.y.hall (bg q false v) x - reverseMap q.y.hall (bg q d v) x))
include r drift

theorem slipway {a} (ga : View.Good q.y.hall a) (ha : 0 ≤ a.x) :
    Gulf.Slipway q.y (observed q.y.hall (bg q d v) a) a := by
  have g := r.view d v
  have e := g.obs_shift (g.span ga)
  refine ⟨ga, by chill (r.frost d) [e,ha],fun hx => ?_⟩
  change a.x ≤ 3 * (dial q false).Hdiam at hx
  have := drift (observed q.y.hall (bg q d v) a)
  rwa [(r.view false v).reverse_fixed (by chill (r.frost false) [hx,e,ha]), g.rd] at this

theorem coast {x x'} (b : Behind q.y.hall (bg q d v) x x') :
    Gulf.Coast q.y x x' := by
  obtain ⟨a,b,ha,hb,k,hx,e,bh,rfl,rfl⟩ := b
  exact ⟨a,b,r.slipway drift ha hx,r.slipway drift hb (hx.trans_eq e),k,e,bh⟩

end Travel
end

/-! ## Dock width -/

section
variable [Zoom] [PiecerAll]

theorem Revue.stable [GenericTheory] {b} (g : Revue b) {x x'} (h : Revue.Test b x' x)
    {k a} (s : AtLeast (track b k x) a) :
    AtLeast (track b k x') a :=
  s.trans (LapEq.of_high (g.width h k) ExactPrice.one.low).symm.le

theorem Travel.val_track {q} (r : Travel q) (k d w) :
    Zinc.value q (mark k) d w = track (q.day d) k := by
  funext x
  rw [r.value,track,(r.day d).hall]
  rfl

end

section
variable [PiecerAll] [Iron] [Flux] [Bell] [GenericTheory]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem Travel.dock {q} (r : Travel q)
    (old : q.pair → q.z.slip.old = q.y.slip.x)
    {d} (g : Revue (q.day d)) (k) :
    Gulf.Dock q d (mark k) where
  blur {x x'} p fee shoal := by
    rw [r.val_track]
    have e : Price _ (x'-x) := High.price fee
    intro a _
    apply g.stable
    cases d
    · exact .inl (Revue.fee e)
    · exact .inr ⟨Revue.shoal g.cut (e.mono (by
        change q.z.slip.old ≤ _
        rw [old p]
        eprice [q.y.slip.pos])),(shoal rfl).symm⟩
  layout {x} l i _ := by
    rw [Gulf.lit,r.value,Flux.flag] at l
    obtain ⟨a,b,-⟩ := (r.view d x.1).seen
      (show Visible _ _ _ k x.2 from l.symm.imp_left (le_trans (by norm_num)))
    constructor
    · rw [(r.day d).hall]
      change 0.8 * (dial q d).a ≤ _
      chill (r.frost d) [a]
    · rw [(r.day d).hall]
      exact (r.floor (by chill! (r.frost d) [b])).1
    · intro h; exact False.elim (h rfl)
    · intro h; exact False.elim ((by decide : (4:ℤ) ≠ 3) h)
    · intro h; exact False.elim ((by decide : ¬(5:ℤ) ≤ 4) h)

end

/-! ## Feeding from an era -/

variable [PiecerAll] [Show] [Aperture] [Vista] [Bell] [Rider] [Cellar] [Chock]

namespace Flurry

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {e : Ensemble} (hp : p.OK) (he : e.OK p)
include hp he

theorem seen {a : Take} {d}
    (ra : a.role = .fly) (pa : a.plays) (day : a.b = e.coupon.day d) (k v) :
    Lit e.coupon.y.hall (dial e.coupon d) (bg e.coupon d v) a.color k a.crop
      (lamp (a.half k v)) (drum a) := by
  have h := lit hp (Take.valid_day he pa day) ra k v
  rw [day,day_eq,(he.day d).hall,← he.y.hall,← day_eq] at h
  exact h

theorem swooped [Film] {a : Take} {d k v x x'}
    (ra : a.role = .fly) (pa : a.plays) (day : a.b = e.coupon.day d)
    (h : D.Geo.Swoop ((a.stave v).wing k) x x') :
    Behind e.coupon.y.hall (bg e.coupon d v) x x' := by
  have b := swoop hp (Take.valid_day he pa day) ra h
  rw [day,day_eq,(he.day d).hall,← he.y.hall,← day_eq] at b
  exact b

end Flurry

variable [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]
variable [Forecast.Ready] [GenericTheory]

namespace Flurry

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {e : Ensemble} (hp : p.OK) (he : e.OK p)
include hp he

theorem drift (d v x) :
    Price (e.coupon.y.slip.x * c 180)
      (reverseMap e.coupon.y.hall (bg e.coupon false v) x -
        reverseMap e.coupon.y.hall (bg e.coupon d v) x) := by
  cases d
  · rw [sub_self]
    exact .zero
  have a := Frost.across hp he v x
  rw [← he.y.hall] at a
  apply Cart.price_size.mp
  refine ((Price.mon _).of_le (Cart.size_nonneg _) a).mono ?_
  change e.y.b.slip.x * c 180 ≤ _
  eprice [e.y.b.slip.pos]

variable [Iron] [Grain] [Peaks] [Rim.Ripple]

theorem clinker : Gulf.Clinker e.coupon .fly := by
  intro a ra pa day _ v k w b hc hs _ ht x _ _
  have l := seen hp he (d := false) ra pa day k v
  refine ((winter hp he).retire (l.end_taper hc hs ht)).imp_right ?_
  rintro ⟨X,v,r,h⟩
  exact ⟨X,v,r.trans_lt (by decide),h⟩

theorem slipstream [Fit] [Film] : Gulf.Slipstream e.coupon where
  clinker := clinker hp he
  coast _ rowing h := by
    obtain ⟨ra,pa,l|r⟩ := rowing
    · exact (travel hp he).coast (drift hp he false _) (swooped hp he ra pa l.1 h)
    · exact (travel hp he).coast (drift hp he true _) (swooped hp he ra pa r.1 h)
  gate := (travel hp he).gate
  belt x hx := by
    have w := winter hp he
    have a : 0.75 * (dial e.coupon false).Hdiam ≤ _ := hx.1
    exact w.belt_at (by chill (w.frost false) [a])
      (by chill! (w.frost false) [hx.2]) false

end Flurry

variable [Iron] [Fit]

theorem port [Flux] [Slide] : Gulf.FlyPort where
  docks hp he d X vx rx := by
    obtain ⟨k,rfl⟩ := flight rx vx
    apply (travel hp he).dock
    · intro pair
      obtain ⟨a,b,-⟩ := he.pair pair
      rename_i p e
      change e.z.b.slip.old = e.y.b.slip.x
      rw [he.y.edition.slip,he.z.edition.slip,a,b]
      rfl
    · rw [day_eq]
      exact revue hp (he.day d)

variable [Grain] [Peaks] [Rim.Ripple]

theorem mouth [Film] : Gulf.Flymouth where
  slipstream hp he := Flurry.slipstream hp he

theorem nest [Loom] [Facia] [HarmonyLoom] : Nest where
  sighted hp hy := (winter hp hy.solo).sighted

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.port
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.mouth
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.nest

/-!
# Wake: Moving on the leg

For the glider layer.

* The basic motion argument (`Showing.skate`) applies when we
  see through a frame (like an exposure camera) and move at
  constant angular velocity, on a certain outward segment
  (away from the hinge). Includes checking placement in the
  kernel of velocities for testing cap contacts.
* We apply this to march on a lamp. The time orientation
  conditions in the march once again translate to conditions at
  angles, so these walks are included.

This also finishes the local sleeve contact checks for the layer.
We then use path-following to check the layer's contribution
to the symmetry argument (comparing zones).
-/

section
open ZoomCalc T.Glide Stage Silo

open Geod Zinc ZoomCalc.BigZ Filter
open ZoomCalc.Cart (size)
open scoped Matrix

/-! ## Bending to follow a glider -/

variable [Zoom]

def sled (b : Ann K) (v : View) (y : K) : K4 :=
  (v.bend b y).q

namespace Bend
variable (b : Ann K) (v : View)

/-- In the chart. -/
def shift (y : K) : K4 :=
  b.advance (b.pocket v.q,(y-v.Y)/b.a)

theorem formula (y) :
    sled b v y = ![(shift b v y 0) / b.red / b.pocketUnit,
      shift b v y 1 * 3 / b.pocketUnit,v.x,y] := rfl

theorem start {w} (r : b.Regular w) (h : b.Near (b.atDepth v.x)) :
    v.bend b v.Y = v := by
  have e : shift b v v.Y = b.pocket v.q := by
    rw [shift,sub_self,zero_div]
    exact r.advance_zero h
  change View.mk v.leg (sled b v v.Y) = v
  rw [formula,e]
  change View.mk v.leg ![(b.unpocket (b.pocket v.q)) 0,(b.unpocket (b.pocket v.q)) 1,_,_] = _
  rw [r.unpocket_pocket]
  suffices ![v.q 0,v.q 1,v.x,v.Y] = v.q by rw [this]
  ext i; fin_cases i <;> rfl

private theorem times {f : K → K} {x c a} (h : HasDifZ f x c a) (m : K) :
    HasDifZ (fun t => f t * m) x c (a * m) := by
  simpa only [mul_zero,add_zero] using h.mul (.const m)

def velocity (y c : K) : K4 :=
  let u := (c / b.a) • b.vel (shift b v y)
  ![u 0 / b.red / b.pocketUnit, u 1 * 3 / b.pocketUnit, 0, c]

variable {w} (r : b.Regular w) (h : b.Near ((b.pocket v.q) 2))
include r h

theorem lifts : Lifts (sled b v) := by
  have a : Lifts (shift b v) :=
    r.advance_lifts.comp ((LiftsOn.const _).pair
      ((LiftsOn.id.sub (.const v.Y)).div (.const b.a) (fun _ _ => r.a.pos.ne')))
      (fun _ _ => h)
  rw [funext (formula b v)]
  simp only [div_eq_mul_inv]
  refine .pi fun i => ?_
  fin_cases i
  · exact ((a.apply 0).mul (.const _)).mul (.const _)
  · exact ((a.apply 1).mul (.const _)).mul (.const _)
  · exact .const _
  · exact .id

variable [ArcTheory]

theorem rule (y c) :
    HolAt (sled b v) y ∧ HasDifZ (sled b v) y c (velocity b v y c) := by
  let f (t : K) := (t - v.Y) / b.a
  have ff : HolAt f y :=
    (HolAt.id.sub (.const _)).div (.const _) r.a.pos.ne'
  have fd : HasDifZ f y c (c/b.a) := by
    simp only [f,div_eq_mul_inv]
    apply times
    simpa only [sub_zero] using (HasDifZ.id (x := y) (v := c)).sub (.const v.Y)
  have ha : HolAt (fun t => b.advance (b.pocket v.q,t)) (f y) :=
    (r.advance_hol h _).comp ((HolAt.const _).pair .id)
  have a : HolAt (shift b v) y := ha.comp ff
  have d : HasDifZ (shift b v) y c ((c/b.a) • b.vel (shift b v y)) := by
    have t := fd.comp ha
    rw [ha.difZ_eq_smul,(ha.hasDifZ 1).uniq (r.advance_curve h _)] at t
    exact t
  rw [funext (formula b v)]
  simp only [div_eq_mul_inv]
  constructor
  · refine holAt_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact ((a.apply 0).mul (.const _)).mul (.const _)
    · exact ((a.apply 1).mul (.const _)).mul (.const _)
    · exact .const _
    · exact .id
  · rw [velocity]
    simp only [div_eq_mul_inv] at d ⊢
    refine hasDifZ_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact times (times (d.apply 0) _) _
    · exact times (times (d.apply 1) _) _
    · exact .const _
    · exact .id

end Bend

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

/-- Moving at latitude. -/
def glide (h : Hall K) (g : Background K) (v : View) (y : K) : K4 :=
  observed h g (v.bend h.ann y)

namespace Showing
variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

open Bend
variable {v : View}

theorem glide_end (hv : v.Good h) :
    glide h g v v.Y = observed h g v := by
  obtain ⟨_,rg⟩ := r.rg
  rw [glide,start _ _ rg (r.near hv.1)]

theorem glide_lifts (hv : v.Good h) : Lifts (glide h g v) := by
  obtain ⟨_,rg⟩ := r.rg
  exact r.lifts.comp (r.kin.chart_lifts.comp (Bend.lifts _ _ rg (r.near hv.1))
    (fun _ _ => r.band hv.1)) (fun _ _ => trivial)

variable [ArcTheory]

theorem glide_hol (hv : v.Good h) (y) : HolAt (glide h g v) y := by
  obtain ⟨_,rg⟩ := r.rg
  exact (r.cam.hol _).comp ((r.kin.chart_hol (r.band (q := sled _ _ y) hv.1)).comp
    (rule _ _ rg (r.near hv.1) y 0).1)

variable [GenericTheory]

omit [ArcTheory] in
theorem bend_speed (hv : v.Good h) (y) {c} (hc : |c| ≤ 2) :
    size (velocity h.ann v y c) ≤ (h.d ^ s 605)⁻¹ := by
  obtain ⟨_,rg⟩ := r.rg
  have u : shift h.ann v y ∈ h.ann.band :=
    rg.near_wide (rg.advance_near (r.near hv.1) _)
  have red : 1 ≤ h.ann.red := by
    rw [rg.red]
    ksolve [K.sqrt_nonneg 3,K.sq_sqrt (by norm_num : (0 : K) ≤ 3)]
  have unit : h.d ^ s 601 ≤ h.ann.pocketUnit := by
    unfold Spine.pocketUnit
    chill r.frost [r.coarse.len.1,r.a]
  unfold velocity
  dsimp only
  let z := (c / h.ann.a) • h.ann.vel (shift h.ann v y)
  have hz : size z ≤ (h.d ^ s 602)⁻¹ := by
    unfold z
    chill! +size r.frost [r.vel u,r.a,hc]
  apply size_pi_le (by chill r.frost [])
  intro i
  rw [Cart.size_k]
  have hi (i) : |z i| ≤ _ := (Cart.size_k _).symm.trans_le ((size_apply_le z i).trans hz)
  fin_cases i
  · change |z 0 / _ / _| ≤ _
    have : |z 0 / h.ann.red| ≤ |z 0| := by
      rw [abs_div]
      exact div_le_self (abs_nonneg _) (red.trans (le_abs_self _))
    chill r.frost [this.trans (hi 0),unit]
  · change |z 1 * _ / _| ≤ _
    chill r.frost [hi 1,unit]
  · change |(0:K)| ≤ _
    chill r.frost []
  · exact hc.trans (by chill r.frost [])

theorem glide_kernel (hv : v.Good h) {y} (hy : y ∈ v.aft h)
    {c} (hc : |c| ∈ Set.Icc (h.d ^ s 605) 2) (o : Spray.Outward h (v.bend h.ann y) c) :
    Kernel h (glide h g v y) (difZ (glide h g v) y c) := by
  have span := r.span (r.good_aft hv hy)
  have b : sled h.ann v y ∈ h.ann.pocketBand := r.band span.1
  have d := r.bend_speed hv y hc.2
  apply r.motion span _ d rfl hc.1 o
  · obtain ⟨_,rg⟩ := r.rg
    have p := ((rule _ _ rg (r.near hv.1) y c).2.comp (r.kin.chart_hol b)).comp (r.fwd_hol _)
    rw [r.kin.chart_dif b] at p
    rw [((r.glide_hol hv y).hasDifZ _).uniq p, ← Cart.size_neg,neg_sub]
    refine (r.fwd_dif _ _).trans ?_
    chill! +size r.frost [r.kin.jac_size b,d]
  · exact (r.obs_drift span).trans (by chill! r.frost [span.1])

end Showing

/-! ## Skating -/

/-- We see the slot at this view, and in a swing actually have
illumination in a loose sense. -/
structure Enabled (h : Hall K) (w : D.Dial K) (g : Background K)
    (v : View) (swing : Bool) : Prop where
  good : v.Good h
  see : Moor h w v ∨
    swing = false ∧ -69 ≤ pointsAt h w g v.leg (observed h g v)

namespace Showing
variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

variable {v : View}

theorem sustain {swing} (hv : Enabled h w g v swing) {y} (hy : y ∈ v.aft h) :
    Visible h w g v.leg (glide h g v y) ∧ (swing → Flag h w g v.leg (glide h g v y)) := by
  have g' := r.good_aft hv.good hy
  rcases hv.see with m|⟨rfl,a⟩
  · have f : Flag h w g v.leg (glide h g v y) :=
      ⟨_, ⟨g',m.depth,(le_min m.angle (by chill! r.frost [r.door])).trans
        (r.margin_aft hy)⟩, rfl,rfl⟩
    exact ⟨.inr f,fun _ => f⟩
  · refine ⟨.inl ?_, by simp⟩
    rw [r.score (r.span hv.good)] at a
    change -69 ≤ pointsAt h w g (v.bend h.ann y).leg (observed h g _)
    rw [r.score (r.span g'),show (v.bend h.ann y).x = v.x from rfl]
    chill! r.frost [a,r.margin_aft hy,r.door]

theorem outward {y c L} (hy : y ∈ v.aft h) (hl : 0 < L) (hc : h.d ^ s 605 ≤ |c|)
    (e : y + L*c = v.Y) {t} (ht : t ∈ Set.Icc 0 L) :
    y + t*c ∈ v.aft h ∧ Spray.Outward h (v.bend h.ann (y+t*c)) c := by
  unfold Spray.Outward
  rw [show (v.bend h.ann (y+t*c)).Y = y+t*c from rfl,
    show (v.bend h.ann (y+t*c)).leg = v.leg from rfl]
  rw [View.aft,Set.mem_Icc]
  chill r.frost [hy.1,hy.2,hl,hc,e,ht.1,ht.2]

variable [ArcTheory] [GenericTheory]

/-- We can skate at constant speed from any point to the aft. -/
theorem skate {l : Walk} (hv : Enabled h w g v l.swing)
    (hl : 0 < l.length) {y c} (hy : y ∈ v.aft h)
    (hc : |c| ∈ Set.Icc (h.d ^ s 605) 2) (e : y + l.length*c = v.Y)
    (germ : ∀ t ∈ l.span, l.run =ᶠ[nhdsZ t] fun t => glide h g v (y+t*c)) :
    Skates h w g v.leg l := by
  have pos t ht : l.run t = glide h g v (y+t*c) :=
    mem_of_mem_nhdsZ (S := {t | l.run t = glide h g v (y+t*c)}) (germ t ht)
  have lin (t : K) : HolAt (fun a => y+a*c) t :=
    (HolAt.const _).add (HolAt.id.mul (.const _))
  have dif (t : K) : HasDifZ (fun a => y+a*c) t 1 c := by
    simpa only [one_mul,zero_add] using
      (HasDifZ.const y).add (Bend.times (HasDifZ.id (x := t) (v := 1)) c)
  have stays {t} (ht : t ∈ l.span) := r.outward hy hl hc.1 e ht
  exact {
    regular := ((r.glide_lifts hv.good).comp
      ((LiftsOn.const y).add (LiftsOn.id.mul (.const c))) (fun _ _ => trivial)).congr
      (fun t ht => (pos t ht).symm)
    hol ht := ((r.glide_hol hv.good _).comp (lin _)).congr (germ _ ht).symm
    flag ht := (pos _ ht).symm ▸ (r.sustain hv (stays ht).1).2
    visible ht := (pos _ ht).symm ▸ (r.sustain hv (stays ht).1).1
    level := ⟨v.x,fun t ht => by
      rw [pos t ht]
      exact (r.read (r.span (r.good_aft hv.good (stays ht).1))).1⟩
    direction {t} ht := by
      have a := r.glide_hol hv.good (y+t*c)
      rw [pos t ht,Walk.velocity,difZ_congr (germ t ht),
        ((a.comp (f := fun t => y+t*c) (lin t)).hasDifZ _).uniq ((dif t).comp a)]
      exact r.glide_kernel hv.good (stays ht).1 hc (stays ht).2 }

end Showing

variable [PiecerAll] [Show] [Fit] [Iron] [Flux] [ArcTheory] [GenericTheory]

/-- Following to an enabled view from any point of its path. -/
theorem Travel.voyage {c} (r : Travel c) {d v a}
    (hv : Enabled c.y.hall (dial c d) (bg c d v) a false)
    {y} (hy : y ∈ a.path c.y.hall) :
    let x := observed c.y.hall (bg c d v) a
    let z := glide c.y.hall (bg c d v) a y
    z = x ∨ ∃ l : Walk, Step c (mark a.leg) l ∧ l.v = v ∧
      l.run l.length = x ∧ l.run 0 = z := by
  dsimp only
  have k := r.view d v
  by_cases e : y = a.Y
  · left; rw [e,k.glide_end hv.good]
  right
  let L := |a.Y - y|
  have hL : 0 < L := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))
  obtain ⟨c',hc',e'⟩ : ∃ b : K, |b| = 1 ∧ y + L*b = a.Y := by
    unfold L
    rcases le_total y a.Y with h|h
    · exact ⟨1,abs_one,by ksolve [h]⟩
    · exact ⟨-1,by simp,by ksolve [h]⟩
  have aft : y ∈ a.aft c.y.hall := by
    rw [View.path,Set.mem_uIcc] at hy
    rw [View.aft,Set.mem_Icc]
    chill! k.frost [hy]
  let l : Walk := ⟨fun t => glide c.y.hall (bg c d v) a (y+t*c'),L,d,v,false⟩
  refine ⟨l,⟨valid _,hL,(Flux.step ..).mpr ?_⟩,rfl,?_,?_⟩
  · exact k.skate hv hL aft
      (show |c'| ∈ _ from ⟨by chill k.frost [hc'],by ksolve [hc']⟩)
      e' (fun _ _ => EventuallyEq.rfl)
  · change glide _ _ _ (y+L*c') = _
    rw [e',k.glide_end hv.good]
  · change glide _ _ _ (y+0*c') = _
    rw [zero_mul,add_zero]

end

section
open ZoomCalc T.Glide Stage Silo Zinc Geod Filter

/-! ## March on a lamp -/

section
variable [Zoom]

private def marchTick (s t u : K) := if s < t then s+u else s-u

private theorem marchTick_lands (s t) : marchTick s t |t-s| = t := by
  unfold marchTick
  split <;> rename_i h <;> ksolve [h]

private theorem marchTick_between {s t u} (hu : u ∈ Set.Icc 0 |t-s|) :
    marchTick s t u ∈ Set.uIcc s t := by
  rw [Set.mem_uIcc,marchTick]
  split <;> rename_i h <;> ksolve [hu.1,hu.2,h]

private theorem marchTick_cont (s t u) : LimZ (nhdsZ u) (marchTick s t) (marchTick s t u) := by
  unfold marchTick
  by_cases h : s < t
  · simp only [ite_eq_left h]; exact (LimZ.const _).add .id
  · simp only [ite_eq_right h]; exact (LimZ.const _).sub .id

end

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

section
variable [Zoom]

namespace Lit
variable {h : Hall K} {w : D.Dial K} {g : Background K}
variable {j : Year.Color} {e : Bool} {k : Crop} {l : Lantern} {d : Drum}
variable (r : Lit h w g j e k l d)
include r

local notation "frame" => d.frame h j e

theorem flag {c} (hs : l.Shows c) :
    Flag h w g ((model j).leg e) (l.pos c) :=
  ⟨_, r.moor hs,leg_frame _,(r.lights.shows hs).2⟩

private theorem stroke (b s₀ t) :
    ∃ c : K, |c| ∈ Set.Icc (h.d ^ s 605) 2 ∧
      ∀ u, (frame (b,s₀)).Y + u*c = (frame (b,marchTick s₀ t u)).Y := by
  have z : |speed h e d b| ∈ Set.Icc (h.d ^ s 605) 2 := by
    rw [Set.mem_Icc]
    chill r.frost [r.speed_abs b,r.a]
  by_cases p : s₀ < t
  · exact ⟨_, z, fun u => by rw [angle,angle,marchTick,ite_eq_left p]; ring⟩
  · exact ⟨-speed h e d b, by rwa [abs_neg],
      fun u => by rw [angle,angle,marchTick,ite_eq_right p]; ring⟩

variable [ArcTheory] [GenericTheory]

theorem skate_march (day v) {b s t}
    (ht : 0 < l.light (b,t))
    (dir : (s < t ∧ 0 < l.minus (b,s)) ∨ (t < s ∧ 0 < l.plus (b,s)))
    (germ : ∀ u ∈ Set.uIcc s t, observed h g ∘ frame =ᶠ[nhdsZ (b,u)] l.pos) :
    Skates h w g ((model j).leg e) (marching day v l.pos b s t) := by
  have ne : s ≠ t := dir.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have hy := r.aft (dir.imp (And.imp_left (·.le)) (And.imp_left (·.le)))
  have m := r.moor (.inl ht)
  obtain ⟨c,hc,move⟩ := r.stroke b s t
  refine r.skate ⟨m.good,.inl m⟩ (marching.length_pos _ _ _ _ _ _ ne) hy hc ?_ ?_
  · exact (move _).trans (by change (frame (b,marchTick _ _ |t-s|)).Y = _; rw [marchTick_lands])
  · intro u hu
    have base := germ _ (marchTick_between hu)
    filter_upwards [((LimZ.const b).pair (marchTick_cont s t u)).tendsto.eventually base] with i hi
    rw [glide,move]
    refine hi.symm.trans (congrArg (observed h g) (r.bend (r.span m.good) _))

end Lit
end

variable [PiecerAll] [Show] [Aperture] [Vista] [Bell] [Rider]
variable [Cellar] [Chock] [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]
variable [Forecast.Ready] [GenericTheory]
variable [Iron] [Flux] [Fit] [Grain] [Peaks] [Rim.Ripple] [Film] [ArcTheory]

namespace Flurry
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {e : Ensemble} (hp : p.OK) (he : e.OK p)
include hp he

theorem hop {a : Take} {d}
    (ra : a.role = .fly) (pa : a.plays) (day : a.b = e.coupon.day d) (k v) :
    Hop e.coupon (mark ((model a.color).leg k)) d v (a.half k v) := by
  have ha := Take.valid_day he pa day
  have r := seen hp he ra pa day k v
  constructor
  · exact valid _
  · intro c hs
    rw [Flux.flag]
    exact r.flag hs
  · intro b s t hs ht dir
    rw [Flux.step]
    refine r.skate_march d v ht dir (fun u hu => ?_)
    have h := (Film.clean hp ha).light_mid hs ht hu
    have g := ((Cellar.screens hp).seen ha ra).germ (.inl h)
    rw [Fly.frame,day,day_eq,(he.day d).hall,← he.y.hall,← day_eq] at g
    exact g
  · intro c h hs _ ht far w
    obtain ⟨X,m,rank,v⟩ := (winter hp he).far_ends (x := (v,_)) (r.end_taper h hs ht) far w
    exact ⟨X,m,rank.trans_lt (by decide : (3:ℤ)<4),v⟩

theorem hops : Hops e.coupon .fly := by
  intro color play d v crop k
  have tok : token .fly color k = mark ((model color).leg k) := by
    rw [token,Fit.eq,Show.slot]
    rfl
  rw [tok]
  exact hop hp he (a := ⟨.fly,color,crop,false,e.coupon.day d⟩) rfl play rfl k v

end Flurry

theorem funds [RimFunds] : FlyFunds where
  funds hp he := (winter hp he).funds (RimFunds.funds hp he) (Flurry.hops hp he)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.funds

section
open ZoomCalc T.Glide Stage Silo Zinc Geod Wallet

/-! ## Comparing two nominations on a zone

For agreement of lamps, we use both the depth in a mask and the
ability to follow, in the mask, to trace back to the hinge.
For a slot's valuation we want that motion even without a lamp,
thus the skating argument. -/

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

section
variable [Zoom] {h : Hall K} {w : D.Dial K} {g : Background K}

theorem Showing.far_limit (r : Showing h w g)
    {u} (hu : View.Span h u) (hx : far h (observed h g u)) (k k') :
    2 * max (limit h w k) (limit h w k') ≤ u.x := by
  have t (k) : limit h w k ≤ (h.d ^ s 630)/10 := by
    cases k
    · change 0 ≤ _
      chill r.frost []
    · change 1e-11 * w.W ≤ _
      chill r.frost []
    · exact le_rfl
  unfold far at hx
  chill r.frost [max_le (t k) (t k'),hx,r.obs_shift hu]

end

variable [PiecerAll] [Show] [Fit] [Iron] [Flux] [Grain] [Peaks]
variable [ArcTheory] [GenericTheory] [Loom]

namespace Travel

variable [Zoom]
variable {c f : Coupon} (r : Travel c)
variable {v w : K} {P : Panel} {a : ℝ}
variable (g : Glaze c v P a) (hs : Silvering c f v w P a)
include r g hs

theorem along {d u}
    (e : Enabled c.y.hall (dial c d) (bg c d v) u false)
    (hx : observed c.y.hall (bg c d v) u ∈ mask c.y v P a) :
    Along c.y.hall (bg c d v) (bg f d w) u := by
  intro y hy
  apply g.nom hs d
  change glide _ _ _ _ ∈ _
  rcases r.voyage e hy with e|⟨l,step,vl,el,ey⟩
  · exact e.symm ▸ hx
  · rw [← ey]
    exact g.back step vl (el.symm ▸ hx) 0 ⟨le_rfl,step.length.le⟩

/-- Same valuation at an acquired point. -/
theorem reco (r' : Travel f) {d x k}
    (m : Replay c.y.hall (bg c d v) (bg f d w))
    (hx : x ∈ mask c.y v P a) (s : -69 ≤ charge c d k (v,x)) :
    charge c d k (v,x) = charge f d k (w,x) := by
  have eh : c.y.hall = f.y.hall := congrArg Ticket.hall (hs.ticket false)
  have ed : dial c d = dial f d :=
    congrArg Slip.dial (congrArg Ticket.slip (hs.ticket d))
  have r₁ := r.view d v
  have r₂ := r'.view d w
  rw [← eh,← ed] at r₂
  unfold charge
  rw [← eh,← ed]
  obtain ⟨u,hu,rfl,rfl⟩ := r₁.find_point (lt_of_lt_of_le (by norm_num) s)
  have e := m.match_path hu (r.along g hs ⟨hu,.inr ⟨rfl,s⟩⟩ hx)
  dsimp only
  rw [r₁.score (r₁.span hu),e,r₂.score (r₁.span hu)]

/-- Passing through a lamp observation. -/
theorem tips {A B : Take} {d}
    (da : A.b = c.day d) (db : B.b = f.day d)
    (lit : ∀ k, Lit c.y.hall (dial c d) (bg c d v) A.color k A.crop
      (lamp (A.half k v)) (drum A))
    (rerun : Rerun A B)
    (x) (hx : x ∈ mask c.y v P a) :
    A.Tip B v w x := by
  rintro e i sh rfl
  have sh' : (lamp (A.half e v)).Shows i := sh.imp_right Or.inl
  have m := (lit e).moor sh'
  have hv := ((lit e).lights.shows sh').2
  change (lamp (A.half e v)).pos i ∈ _ at hx
  rw [← hv] at hx
  apply rerun v w sh
  · right
    rw [Fly.frame,da,(r.day d).hall]
    exact (lit e).far_limit ((lit e).span m.good) (((g.mem _).mp hx).1) _ _
  · rw [Fly.frame,da,db,(r.day d).hall]
    exact r.along g hs ⟨m.good,.inl m⟩ hx

end Travel

variable [Aperture] [Vista] [Bell] [Rider] [Cellar] [Chock]
variable [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust] [Forecast.Ready]
variable [Facia] [Lock] [Bank]

theorem silver : FlySilver where
  refines := by
    intro _ _ _ _ p e f v w P a hp he hf hs
    have g := (Bank.gold hp he).silverGlaze (Lock.frame hp he.y) hs
    have r := travel hp he
    have r' := travel hp hf
    constructor
    · intro X x _ rx vx hx s
      obtain ⟨k,rfl⟩ := flight rx vx
      rw [r.value] at s
      rw [r.value,r'.value,r.reco g hs r' _ hx (le_trans (by norm_num) s)]
      change Replay e.y.b.hall (e.z.b.nom v) (f.z.b.nom w)
      rw [he.y.hall]
      exact (Cellar.screens hp).palace.replay
        (Frost.reel hp he.z v (le_max_left ..) (le_max_right ..))
        (Frost.reel hp hf.z w (le_max_left ..) (le_max_right ..))
    · intro d A B ra same da db play
      have play' : B.plays := by
        rw [Take.plays,← same.role,← same.color]
        exact play
      exact r.tips g hs da db (fun k => Flurry.seen hp he ra play da k v)
        ((Cellar.screens hp).rerun (Take.valid_day he play da) (Take.valid_day hf play' db)
          ra same)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.silver

/-!
# Sound: Paths through glider connector reach

For ADS rgeo. Paths both for path-to-waste and paths-in-overlaps
can use a simple route: go along a level in viewing coordinates,
varying only the pocket angle. It's brief in ordinary Cartesian
coordinates of this problem, and maintains all depth information.
For path-to-waste we cash in at one end, starting in a coating;
this cashes on the cap side. For overlaps we provide orbits along
a depth strip to both sides, cashing in *with* the short-chord
coverage as well. Different slot priority poses no problem: the
different slots of this layer operate on disjoint portions.

-/

section
open ZoomCalc T.Glide Stage Silo

open ZoomCalc.Cart (size)
open Room (Pin)
open Geod Zinc
open D.Geo (AtLeast Lap LapEq)
open ZoomCalc.BigZ
open Jetty hiding pen
open scoped Matrix

variable [Zoom]

/-! ## Sailing straight across -/

section

/-- Straight route at a constant depth in stationary coordinates.
Not to be confused with bending to follow an actual glider. -/
def across (a : View) (t : K) : View :=
  ⟨a.leg, a.q + (t - a.Y) • Pi.single 3 1⟩

theorem across_leg (a t) : (across a t).leg = a.leg := rfl

theorem across_self (a : View) : across a a.Y = a := by simp [across]

theorem across_Y (a t) : (across a t).Y = t := by simp [across,View.Y]

theorem across_x (a t) : (across a t).x = a.x := by simp [across,View.x]

theorem across_sub (a t s) :
    (across a t).q - (across a s).q = Pi.single 3 (t-s) := by
  rw [across,across]
  dsimp only
  rw [add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right]
  funext i
  by_cases e : i = 3 <;> simp [e]

end

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

def sail (h : Hall K) (g : Background K) (a : View) (t : K) :=
  observed h g (across a t)

namespace Showing

variable {h : Hall K} {w : D.Dial K} {g : Background K}
variable (r : Showing h w g) {a : View}
include r

theorem sail_lifts (hx : |a.x| ≤ 2 * tip h) : Lifts (sail h g a) := by
  have l : Lifts (fun t => (across a t).q) :=
    (LiftsOn.const _).add ((LiftsOn.id.sub (LiftsOn.const _)).smul (LiftsOn.const _))
  have m : Lifts (fun t => (across a t).cart h.ann) :=
    r.kin.chart_lifts.comp l (fun _ _ =>
      r.band (by rw [← View.x,across_x]; exact hx))
  exact r.lifts.comp m (Set.mapsTo_univ ..)

section
variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem straight_fee (hx : |a.x| ≤ 2 * tip h) (t s : K) :
    size ((across a t).cart h.ann - (across a s).cart h.ann) ≤
      2 * h.ann.pocketUnit * |t-s| := by
  obtain ⟨_,rg⟩ := r.rg
  have fee : 0 ≤ 2 * h.ann.pocketUnit * |t-s| := by ksolve [rg.pocketUnit_pos]
  unfold View.cart
  refine Opens.segment r.kin.chart_lifts ?_ fee ?_
  · rw [across_sub]
    intro u _
    apply r.band
    rw [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (by decide),smul_zero,add_zero,
      ← View.x,across_x]
    exact hx
  intro z hz
  refine ⟨_,(r.kin.chart_hol hz).hasDifZ _,?_⟩
  rw [r.kin.chart_dif hz,across_sub,Matrix.mulVec_single]
  refine size_pi_le fee ?_
  intro i
  rw [Cart.size_k]
  change |T.Glide.jac h.ann.pocketChart z i 3 * (t-s)| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (rg.pocket_jac hz _ _) (abs_nonneg _)

theorem cruise (hx : |a.x| ≤ 2 * tip h) {lo hi} (b : hi - lo ≤ 4 * h.ann.a) :
    Jetty.Cruise h.h (sail h g a) lo hi := by
  obtain ⟨_,rg⟩ := r.rg
  have u := rg.pocketUnit_pos
  have len : 3 * h.ann.pocketUnit * (hi - lo) ≤ 12 * h.ann.len := by
    unfold Spine.pocketUnit
    ksolve [b,r.quarter.scale,rg.len.pos]
  refine ⟨(r.sail_lifts hx).mono (Set.subset_univ _),3 * h.ann.pocketUnit,
    by ksolve [u],by ksolve [len,rg.len_small],?_,?_⟩
  · intro t _ s _
    exact (r.bi ((across a t).cart h.ann) ((across a s).cart h.ann)).1.trans
      (by ksolve [r.straight_fee hx t s,u])
  have he : h.ann.len ≤ K.sqrt (K.sqrt h.h) := by
    have a := rg.len.pos
    have b := K.sqrt_nonneg h.h
    have c : h.ann.len ≤ K.sqrt h.h := by
      ksolve [a,b,r.short,rg.len_small,K.sq_sqrt (a.le.trans r.short)]
    ksolve [a,c,rg.len_small,K.sqrt_nonneg (K.sqrt h.h),K.sq_sqrt b]
  exact ⟨lo, fun _ ht _ hs _ _ _ _ => by ksolve [ht.1,hs.2,u,len,he,rg.len.pos]⟩

end

/-! ## Paying all the way across -/

/-- A little in from the ends, depth alone determines score. -/
def headroom (h : Hall K) (a : View) :=
  1.5 * gap h ≤ a.margin h.ann

theorem head_score (ha : a.Span h) (m : headroom h a) :
    pointsAt h w g a.leg (observed h g a) = min 30 (max (-70) (depth h w a.x)) := by
  rw [r.score ha]
  have b : 30 ≤ (a.margin h.ann - gap h) / w.Δ := by
    unfold headroom at m
    chill! r.frost [m]
  ksolve [b]

variable [GenericTheory] [IntegrationTheory] [ArcTheory]

theorem lane (ha : a.Span h) (lo : 0 ≤ a.x) (m : headroom h a) :
    ∃ f u v t, t ∈ Set.Icc u v ∧ f t = observed h g a ∧
      Jetty.Cruise h.h f u v ∧
      (∀ y ∈ Set.Icc u v, pen h g (f y) = pen h g (observed h g a) ∧
        pointsAt h w g a.leg (f y) = pointsAt h w g a.leg (observed h g a)) ∧
      Ends h w g (f u) ∧ Ends h w g (f v) ∧ Rim.Wet h (f u) := by
  let u := h.ann.a * a.leg.lo h.ann + 1.5 * gap h
  let v := h.ann.a * a.leg.hi h.ann - 1.5 * gap h
  have hiff (t) : headroom h (across a t) ↔ t ∈ Set.Icc u v := by
    rw [headroom,View.margin,across_Y,across_leg]
    unfold u v
    rw [Set.mem_Icc]
    constructor <;> intro z <;> ksolve [z]
  have inside := (hiff a.Y).mp (by rwa [across_self])
  have span {t} (ht : t ∈ Set.Icc u v) : (across a t).Span h :=
    ⟨(across_x ..).symm ▸ ha.1,
      lt_of_lt_of_le (by chill! r.frost []) ((hiff _).mpr ht)⟩
  have hel {t} (ht : t ∈ Set.Icc u v) := r.to_hinge (span ht).2.le
  have huv := inside.1.trans inside.2
  have mu := Set.left_mem_Icc.mpr huv
  have mv := Set.right_mem_Icc.mpr huv
  have len : v - u ≤ 4 * h.ann.a := by
    have b := hel mu
    have c := hel mv
    rw [across_Y,across_leg] at b c
    ksolve [b,c]
  have edge (t) (ht : t = u ∨ t = v) : (across a t).margin h.ann ≤ 2 * gap h := by
    rw [View.margin,across_Y,across_leg]
    unfold u v at ht
    chill! r.frost [ht]
  have e {t} (ht : t ∈ Set.Icc u v) (d : t = u ∨ t = v) :
      Ends h w g (sail h g a t) :=
    ⟨_,span ht,(across_x ..).symm ▸ lo,(edge _ d).trans (le_max_left ..),rfl⟩
  refine ⟨_,u,v,a.Y,inside,by rw [sail,across_self],r.cruise ha.1 len,?_,
    e mu (.inl rfl), e mv (.inr rfl),?_⟩
  · intro t ht
    rw [sail,(r.read (span ht)).1,(r.read ha).1,r.head_score ha m]
    rw [← across_leg a t,r.head_score (span ht) ((hiff _).mpr ht),across_x]
    exact ⟨rfl,rfl⟩
  apply r.wet (span mu)
  · have z := r.obs_shift (span mu)
    rw [across_x] at z
    chill r.frost [z,lo]
  exact (edge _ (.inl rfl)).trans (by chill! r.frost [])

end Showing

/-! ## Renewal escape -/

section
variable [PiecerAll] [Iron] [Flux] [Grain] [Peaks]
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [Show] [Fit]

theorem Winter.colony {c} (w : Winter c) {v A δ}
    (a : A ∈ Set.Icc 10 12.5) (d : 0 < δ)
    (wet : ∀ x, Rim.Wet c.y.hall x → x ∈ (returnCourse c v A δ).reach 3) :
    Colony c v A δ .fly where
  radial h := by cases h
  landed rx vx _ _ solid := by
    obtain ⟨_,rfl⟩ := flight rx vx
    exact (Flux.solid solid).elim
  coated {X y x} rx coat z := by
    obtain ⟨k,rfl⟩ := flight rx coat.2.1.valid
    have p : Plinth c.y.hall k y := (w.exposed coat.2.1).2
    have fee := coat.2.2.trans (show _ ≤ c.y.hall.d ^ s 648 by chill (w.frost false) [])
    have g := w.view false v
    let f := pen c.y.hall (bg c false v)
    let m := pointsAt c.y.hall (dial c false) (bg c false v) k
    rw [Flux.reply] at z
    change δ ≤ tip c.y.hall - f x - (50+A) * (dial c false).Δ at z
    have b : A ≤ m x := by
      unfold m
      rw [g.plinth_score p fee]
      change A ≤ min 30 (max (-70) ((_ - f x) / _ - 50))
      chill (w.frost false) [z,d,a.2]
    have thick {x'} (e : f x' = f x) (u : m x' = m x) :
        Jetty.thick c v A δ (mark k) x' := by
      refine ⟨?_,fun y _ => ?_⟩
      · rw [w.value]
        exact b.trans_eq u.symm
      rw [Flux.reply]
      change δ ≤ tip c.y.hall - f x' - (50+A) * (dial c false).Δ
      rwa [e]
    obtain ⟨u,good,rfl,rfl,hx,-,mg⟩ := g.plinth_view p fee
    obtain ⟨F,l,r,t,ht,ex,cost,h,-,-,endpt⟩ :=
      g.lane (g.span good) (by chill g.frost [hx])
        (le_trans (by chill! g.frost []) mg)
    refine Course.via _ (.inr ⟨F,l,r,t,l,cost,ht,Set.left_mem_Icc.mpr (ht.1.trans ht.2),ex,
      .inr ⟨3,by decide,wet _ endpt⟩,?_⟩)
    rw [Set.uIcc_of_ge ht.1]
    intro s hs
    obtain ⟨e,d⟩ := h s ⟨hs.1,hs.2.trans ht.2⟩
    exact .inl ⟨mark u.leg,valid _,rfl,thick e d⟩

end

/-! ## Occupied slots and gates -/

namespace Showing

variable {h : Hall K} {w : D.Dial K} {g : Background K}
variable (r : Showing h w g)
include r

/-- Recovery of the viewed position in the slot. -/
theorem awake {k x} (s : 0 ≤ pointsAt h w g k x) :
    ∃ a : View, a.Span h ∧ a.leg = k ∧ observed h g a = x ∧
      0 ≤ depth h w a.x ∧ 0 ≤ a.x := by
  obtain ⟨a,ga,rfl,rfl⟩ := r.find_point (lt_of_lt_of_le (by norm_num) s)
  have ha := r.span ga
  rw [r.score ha] at s
  exact ⟨a,ha,rfl,rfl,by chill! r.frost [s]⟩

theorem one {k x k'} (s : 0 ≤ pointsAt h w g k x) (s' : 0 ≤ pointsAt h w g k' x) :
    k = k' := by
  obtain ⟨a,ha,rfl,rfl,-⟩ := r.awake s
  obtain ⟨b,hb,rfl,e,-⟩ := r.awake s'
  exact r.leg ha hb e.symm

theorem whole_view {a} (ha : View.Span h a) (lo : 0 ≤ a.x)
    (n : ¬Ends h w g (observed h g a)) :
    headroom h a ∧ 0 ≤ a.clear h w := by
  obtain ⟨m,c⟩ := r.whole (fun f => n ⟨a,ha,lo,f,rfl⟩)
  exact ⟨le_trans (by chill! r.frost []) m,c⟩

end Showing

namespace Lit

variable {h : Hall K} {w : D.Dial K} {g : Background K}
variable {j : Year.Color} {e : Bool} {k : Crop} {d : Drum}
open DSL (Coord)

theorem cast {l} (r : Lit h w g j e k l d) {a : View} (ha : a.Span h)
    (leg : a.leg = (model j).leg e) :
    ∃ c, d.frame h j e c = a := by
  obtain ⟨_,b⟩ := r.circuit
  let c := Table.entry h (model j) (Table.of h (model j)) e a
  let f := d.gain (level h.ann c.1)
  have hc : Table.view h (model j) (Table.of h (model j)) e c = a :=
    (b _ _).cast_entry ha leg
  have s : scaleTime h d.gain (c.1,c.2 / f) = c :=
    Prod.ext rfl (mul_div_cancel₀ _ (ne_of_gt
      (lt_of_lt_of_le (by norm_num) (r.lights.gain _).1)))
  exact ⟨(c.1,c.2/f),by rw [Drum.frame,s,hc]⟩

variable {f : Half K} (r : Lit h w g j e k (lamp f) d)
include r

theorem stays {c} (b : 0 < (lamp f).light c) (n : ¬ Ends h w g ((lamp f).pos c)) :
    pointsAt h w g ((model j).leg e) ((lamp f).pos c) =
      min 30 (max (-70) (depth h w (level h.ann c.1))) := by
  obtain ⟨a,eo⟩ := r.lights.shows (.inl b)
  rw [← eo] at n ⊢
  have ha := r.span a.good
  have m := (r.whole_view ha
    (le_trans (by chill r.frost []) (r.envelope a).1) n).1
  have e := r.head_score ha m
  rwa [x_frame,leg_frame] at e

/-- Positive beat picks a through launch. -/
theorem through (light : ∀ c, 0 < (lamp f).canvas c → 0 < (lamp f).light c)
    {retired : Set K4} (pay : ∀ x, Ends h w g x → x ∈ retired)
    {x} (nx : x ∉ retired) (s : 0 ≤ pointsAt h w g ((model j).leg e) x)
    (b : 0 < d.beat (pen h g x)) :
    Span f.wing
      {y | y ∉ retired → min 2 (pointsAt h w g ((model j).leg e) x) ≤
        pointsAt h w g ((model j).leg e) y} x := by
  obtain ⟨a,ha,k,ev,-,lo⟩ := r.awake s
  obtain ⟨c,rfl⟩ := r.cast ha k
  have clear := (r.whole_view ha lo (fun e => nx (ev ▸ pay _ e))).2
  rw [← ev,(r.read ha).1,x_frame] at b
  have shine := (r.lights.shine c.1).trans (r.lights.power b)
  have canvas := r.lights.peak (by rw [shine]; norm_num) clear
  have l := light c (canvas.symm ▸ zero_lt_one)
  have ex := (r.lights.shows (.inl l)).2.symm.trans ev
  refine ⟨c,ex,le_trans (by norm_num) shine.ge,le_trans (by norm_num) canvas.ge,?_⟩
  intro t ht nt
  have lt := light (c.1,t) (lt_of_lt_of_le (by norm_num) ht)
  exact (min_le_right ..).trans_eq (ex ▸
    (r.stays l (fun e => nx (ex ▸ pay _ e))).trans (r.stays lt (fun e => nt (pay _ e))).symm)

end Lit

/-! ## Marking the pens -/

abbrev Brush := Year.Color × Bool

abbrev whereTo (p : Brush) := (model p.1).leg p.2

variable [PiecerAll] [Show]

abbrev drums (b : Brochure) := Show.drum b.toTicket .full

/-- Eligibility gate: the color is painting a bright band here
*and* the slot of this wing is active. -/
def gate (b : Brochure) (p : Brush) (x : Pin) :=
  max 0 (min ((drums b p.1).beat (inkpot b x)) (track b (whereTo p) x + 1))

abbrev echo (b : Brochure) (x y : Pin) :=
  ∃ t, AxK.shiftT t x.2 = y.2 ∧ Wallet.Tick b x.1 y.1 t

namespace Revue

variable {b : Brochure} (r : Revue b)
variable (timed : Timing b.hall b.slip.dial .full (drums b))
include r timed

theorem mark_gate (p) : Marker (Glacier.echo b) (gate b p) where
  lifts := (LiftsOn.const _).max
    (((timed.beat_lifts p.1).comp r.inkpot_lifts (Set.mapsTo_univ ..)).min
      ((r.track_lifts _).add (.const _)))
  fixed := by
    rintro ⟨v,x⟩ ⟨w,y⟩ ⟨t,e,tk⟩
    change AxK.shiftT t x = y at e
    change Wallet.Tick b v w t at tk
    subst y
    rw [gate,gate,r.echo_shift tk]
    rcases lt_or_ge (-70) (track b (whereTo p) (v,x)) with a|a
    · rw [r.echo_inkpot tk a]
    ksolve [a]

variable [GenericTheory]

theorem durable_gate (p) :
    Durable (Glacier.echo b) (b.slip.x * c 100) (gate b p) where
  toMarker := r.mark_gate timed p
  stable {t x y} _ hy := by
    have g := fee (High.price hy)
    have be := (LapEq.of_high (r.beat timed g p.1) ExactPrice.one.low).symm.le
    have sc := (LapEq.of_high (r.width (.inl g) (whereTo p)) ExactPrice.one.low).symm.le
    rw [gate,gate,AtLeast.max_iff,AtLeast.max_iff,AtLeast.min_iff,AtLeast.min_iff]
    exact Or.imp_right fun ⟨b,t⟩ => ⟨b.trans be,t.trans (sc.add .rfl)⟩

omit timed [Show] in
theorem durable_slot (k) :
    Durable (Glacier.echo b) (b.slip.x * c 100) (track b k) where
  lifts := r.track_lifts k
  fixed {x y} h := by
    obtain ⟨t,e,tk⟩ := h
    exact (congrArg (fun z => track b k (y.1,z)) e.symm).trans (r.echo_shift tk k x.2)
  stable _ hy := r.stable (.inl (fee (High.price hy)))

end Revue

end

section
open ZoomCalc T.Glide Stage Silo
open ZoomCalc.Cart (size)
open Room (Pin)
open Geod Zinc
open D.Geo (AtLeast Lap LapEq)
open ZoomCalc.BigZ
open Jetty hiding pen
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]

/-! ## Pens of a year -/

def stroke [Zoom] (b : Brochure) (p : Brush) : Take :=
  ⟨.fly,p.1,.full,false,b⟩

variable [PiecerAll] [Show]

section
variable [Fit]

theorem uses_iff (i p) :
    uses .fly i p ↔ p.1 ∈ colors ∧ (whereTo p).num = i := by
  rw [uses,adm,Fit.eq,Show.colors,Show.slot]
  rfl

theorem active {i p} (u : uses .fly i p) : Leg.get i = whereTo p := by
  rw [← ((uses_iff ..).mp u).2,Leg.get_num]

theorem number {i} (hi : i ∈ (Piecer.piece .fly).slots) :
    (Leg.get i).num = i :=
  Leg.num_get (Finset.mem_range.mp (slots ▸ hi))

end

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Zoom] [Loom]

abbrev retired (b : Brochure) (v : K) : Set K4 :=
  {x | Gulf.Salvage b 3 10 v x}

abbrev lampStroke (b : Brochure) (p : Brush) (v) := lamp ((stroke b p).half p.2 v)

/-- Inputs for paths on one year. -/
structure Tender (b : Brochure) : Prop extends Revue b where
  timed : Timing b.hall b.slip.dial .full (drums b)
  lit {p} (ok : adm .fly p) (v) : Lit b.hall b.slip.dial (b.nom v)
    p.1 p.2 .full (lampStroke b p v) (drums b p.1)
  light {p} (ok : adm .fly p) (v c) :
    0 < (lampStroke b p v).canvas c → 0 < (lampStroke b p v).light c
  retire (v x) : Ends b.hall b.slip.dial (b.nom v) x → x ∈ retired b v

namespace Tender

variable [Fit]
variable {b : Brochure} (r : Tender b)
include r

theorem cover {v x k} (s : 0 ≤ track b k (v,x)) :
    ∃ p, uses .fly k.num p ∧ 1 ≤ gate b p (v,x) := by
  have g := r.view v
  obtain ⟨a,ha,-,rfl,d,l⟩ := g.awake s
  obtain ⟨i,h⟩ := r.timed.beat k.pair a.x (le_trans (by norm_num) d) (by
    rw [limit,mul_zero]; exact l)
  let p : Brush := (color k.pair i, k.bit)
  have e : whereTo p = k := by
    change (model (color k.pair i)).leg k.bit = k
    rw [model_color,Leg.runs]
  refine ⟨p,(uses_iff ..).mpr ⟨color_mem ..,congrArg Leg.num e⟩,?_⟩
  rw [gate,e]
  refine le_max_of_le_right (le_min ?_ (le_add_of_nonneg_left s))
  exact ((congrArg _ (g.read ha).1).trans h).ge

/-! ### Certificates for the pairwise criterion -/

abbrev merit (b : Brochure) (v : K) (i : ℕ) (x : K4) :=
  track b (Leg.get i) (v,x)

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem visa (v) : Visa b.hall.h (Piecer.piece .fly).slots (uses .fly)
    (retired b v) (merit b v) (merit b v)
    (fun p x => gate b p (v,x))
    (fun p => Span (Jetty.pen b .fly p v)) where
  cover hi _ _ := ⟨_,hi,min_le_right ..⟩
  gate_cover hi _ s := by
    have w := r.cover s
    rwa [number hi] at w
  span {i x p} _ u live s pos := by
    unfold merit at s ⊢
    rw [active u] at s ⊢
    have beat : 0 < (drums b p.1).beat (inkpot b (v,x)) := by
      rw [gate] at pos
      ksolve [pos]
    exact (r.lit u.1 v).through (r.light u.1 v) (r.retire v) live s beat
  orbit {i x} hi live s := by
    have g := r.view v
    obtain ⟨a,ha,k,rfl,-,lo⟩ := g.awake s
    obtain ⟨f,u,w,t,ht,ex,cost,h,eu,ew,-⟩ :=
      g.lane ha lo (g.whole_view ha lo (fun e => live (r.retire _ _ e))).1
    rw [k] at h
    refine ⟨f,u,w,t,ht,ex,cost,r.retire _ _ eu,r.retire _ _ ew,?_,?_⟩

    · intro y hy _
      obtain ⟨e,s⟩ := h y hy
      refine ⟨(min_le_right ..).trans_eq s.symm,fun p u _ => (min_le_right ..).trans_eq ?_⟩
      rw [gate,gate,← active u]
      exact congrArg₂ (fun X S => max 0 (min ((drums b p.1).beat X) (S + 1)))
        e.symm s.symm
    · intro _ _ j hj lt s'
      have q := congrArg Leg.num (g.one s (s.trans s'.le))
      exact False.elim (lt.ne ((number hi).symm.trans (q.trans (number hj))))

theorem pass : Jetty.pass b .fly := by
  have seat (v i) :
      (Piecer.piece .fly).sleeveK b.print (b.ledger v) i =
        ⟨fun _ => merit b v i, merit b v i, fun _ => .blank⟩ :=
    r.seats.formula v i
  unfold Jetty.pass
  dsimp only
  simp only [seat]
  exact ⟨fun i _ => r.durable_slot (Leg.get i),gate b,
    fun p _ => r.durable_gate r.timed p,r.visa⟩

end Tender

/-! ## Paths for taper payoffs at dawn -/

theorem Tender.sparks [Grain] [Peaks] [GenericTheory]
    {c : Coupon} (r : Tender c.y) {v}
    (wet : ∀ x, Rim.Wet c.y.hall x → x ∈ (dawnCourse c v).reach 3) :
    Sparks c v .fly where
  exit h := by cases h
  taper p ok a hc hs _ ht := by
    have g := r.view v
    let x := (lampStroke c.y p v).pos a
    have e : Ends c.y.hall c.y.slip.dial (c.y.nom v) x :=
      (r.lit ok v).end_taper hc hs ht
    change x ∈ (dawnCourse c v).before 4
    rcases le_total (c.y.hall.level x) (0.6 * c.y.slip.dial.Hdiam) with b|b
    · obtain ⟨l,d⟩ := g.near_end e b
      left
      refine ⟨⟨le_trans (by chill r.frost []) l,b.trans (by chill r.frost [])⟩,
        d.mono (by chill r.frost []) (by norm_num)⟩
    exact .inr ⟨3,by decide,wet _ (g.cap_end e b)⟩

end

section
open ZoomCalc T.Glide Stage Silo
open ZoomCalc.Cart (size)
open Room (Pin)
open Geod Zinc
open D.Geo (AtLeast Lap LapEq)
open ZoomCalc.BigZ
open Jetty hiding pen
open scoped Matrix

/-! ## Putting together the path obligations -/

variable [Request] [Design] [Forecast]
variable [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [PiecerAll] [Show] [Aperture] [Vista] [Bell] [Rider]
variable [Cellar] [Chock] [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]
variable [Forecast.Ready] [GenericTheory]
variable [Iron] [Grain] [Peaks] [Rim.Ripple] [Film]
variable [Slide] [Loom] [Facia] [HarmonyLoom]

theorem tender [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
    (hp : p.OK) (hs : s.OK p) : Tender s.b := by
  have valid {q} (ok : adm .fly q) : (stroke s.b q).Valid p := Take.valid_of hs ok rfl
  refine {
    toRevue := revue hp hs
    timed := (Cellar.screens hp).timing hs .full
    lit := fun {q} ok v => lit hp (valid ok) rfl _ v
    light := fun {q} ok v c h => ?_
    retire := fun _ _ e => (winter hp hs.solo).salvaged e
  }
  have a := (((Film.clean hp (valid ok)).solo.fit.broad q.2).groom v).aperture
  exact zero_lt_one.trans_eq (a.light (a := c) h).symm

theorem paid [Rim.Fountain] [Flux] [ArcTheory] [IntegrationTheory] [Fit] : FlyPaid where
  paid hp hs :=
    let g := tender hp hs
    let w := winter hp hs.solo
    let f := Rim.Fountain.flows hp hs
    ⟨g.pass,fun _ => ⟨
      fun v A δ a d => w.colony a d.1 (fun _ => f.renewal v A δ a d),
      fun e b v => g.sparks (fun _ => f.dawn e b v)⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Glacier
