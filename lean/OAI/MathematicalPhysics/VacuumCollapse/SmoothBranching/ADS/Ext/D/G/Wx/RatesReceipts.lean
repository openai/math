module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesTender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesTraverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsForeshore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Geometry through earlier chords

ADS `dann`, cf. F.C.

* Common lit movement estimates through all the chords of this pass.
* The variable-width game on earlier-chord effective edges: probes
  are transportable, and sufficiently narrow to buy prior-chord
  appeals even when substantially broader than the depth taper.
* The warm and day zones; toolkit for the activation zones and
  scalloped roof motion (sequel).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Geo.Shore XPay RealLinear

open ZoomCalc Geo Silo T.Glide Campaign Geo.Signals
open scoped ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Zoom]
variable {y : Slip} {b : Ann K} {x z : K4}

/-! ## Apertures in a climate -/

theorem Climate.admit_iff {Y} (m : Climate y b) (s : Sight b x Y) (r) :
    y.nextDial.Admit b r x ↔ y.nextDial.Ap b r Y :=
  let ⟨_,h,e,a⟩ := Sight.via_pocket m.regular s
  e ▸ a ▸ Dial.admit_pocket m.regular h

theorem Climate.admit_pair {Y Z} (m : Climate y b)
    (s : Sight b x Y) (t : Sight b z Z)
    (d : High y.nextDialPrices.Δ (Z-Y)) (r) :
    y.nextDial.Admit b r x ↔ y.nextDial.Admit b r z := by
  have n : Low y.nextDialPrices.Δ y.nextDial.Δ := (ExactPrice.mon _).low
  have g : 0 ≤ y.nextDial.Δ := (mon_pos _).le
  rw [m.admit_iff s,m.admit_iff t]
  exact ⟨fun h => h.perturb g n d, fun h => h.perturb g n d.sub_symm⟩

/-! ## The lit balcony common conditions -/

structure Balcony (y : Slip) (b : Ann K) (c : Coil) : Prop where
  climate : Climate y b
  tuned : c.Tuned
  ann : c.b = b
  diam : c.diam ≤ y.nextDial.Hdiam
  fee : baseRate y / 2 ≤ c.fee
  side (Y) : c.Center Y → c.ribbon.side Y = 0

namespace Balcony
variable [Jump] [Locate] {c : Coil} (m : Balcony y b c)
include m

theorem bounds (l : Lamp c.wing x) :
    c.taper.lo ≤ b.level x ∧
    |b.level x| ≤ (Signals.M c.roof + 0.1) * c.diam := by
  obtain ⟨a,k,rfl⟩ := l
  have g := (Jump.coil m.tuned).glint k
  have s := m.tuned.spot k
  rw [← m.ann,g.level]
  refine ⟨g.depth,?_⟩
  kshore (units := [m.tuned.pattern.diam_pos]) [s.cap m.tuned.pattern,s.lo,
    g.launch.2,M_range c.roof,fuzz_small]

theorem two (r : c.roof = false) (l : Lamp c.wing x) :
    |b.level x| ≤ 2 * c.diam := by
  have j := (m.bounds l).2
  rw [r] at j
  change _ ≤ (1+0.1) * c.diam at j
  kshore [j,m.tuned.pattern.diam_pos]

theorem short (l : Lamp c.wing x) :
    |b.level x| ≤ 2.1 * c.diam := by
  kshore [(m.bounds l).2,(M_range c.roof).2 * m.tuned.pattern.diam_pos]

theorem field (l : Lamp c.wing x) :
    b.level x ∈ field y :=
  Fuzzy.of_le (by kshore [m.short l,m.diam,m.tuned.pattern.diam_pos])

theorem price (l : Lamp c.wing x) :
    Price (2 * c.fee) (b.level x) :=
  m.tuned.pattern.allowanceD (by kshore [m.short l,m.tuned.pattern.diam_pos])

structure Crossing (b : Ann K) (c : Coil) (x z : K4) (Y Z : K) : Prop where
  here : Sight b x Y
  there : Sight b z Z
  angle : |Y-Z| ≤ 6 * c.ℓ
  depth : Lap c.diam (b.level x) (b.level z)
  gap : b.level z ≤ 1e-7 * c.diam →
    b.level x ≤ b.level z - 1e-4 * c.ℓ * |Y-Z|

theorem crossing (s : Swoop c.wing z x) : ∃ Y Z, Crossing b c x z Y Z := by
  obtain ⟨a,d,r,rfl,rfl⟩ := m.tuned.run s
  have j := Jump.coil m.tuned
  have w := r.ride m.tuned
  rw [← m.ann]
  refine ⟨_,_,m.tuned.sight (m.tuned.lit.wavy r.lit'),
    m.tuned.sight (m.tuned.lit.wavy r.lit),w.angle,?_,?_⟩ <;>
    rw [(j.glint r.lit).level,(j.glint r.lit').level]
  · exact w.descends m.tuned.pattern (.inl (Coil.shove_zero (m.side _ (j.glint r.lit).center)))
  · exact fun k => w.gap m.tuned.pattern (.inl k)

theorem journey (s : Swoop c.wing z x) : Journey y b x z := by
  obtain ⟨_,_,k⟩ := m.crossing s
  refine ⟨m.field s.lamp_stop,m.field s.lamp_start,?_,m.climate.admit_pair k.here k.there ?_⟩
  · rcases le_or_gt (b.level z) (1e-7 * c.diam) with l|l
    · exact Fuzzy.of_le (by kshore (units := [m.tuned.pattern.ℓ_pos]) [k.gap l])
    · change Lap (b.level z) _ _
      kshore [l,k.depth,m.tuned.pattern.diam_pos]
  · exact (m.tuned.pattern.allowanceℓ
      (by kshore [k.angle,m.tuned.pattern.ℓ_pos])).high
        (by rlinear [spacing y,toll y,m.fee])

end Balcony

/-! ## Earlier chords -/

theorem pocket_fee (y : Slip) :
    0 < overhead y ∧ 10^9 * overhead y < over y ∧
    10^9 * over y < extra y ∧
    20 * y.nextDialPrices.pi = baseRate y := by
  refine ⟨(spacing y).1, by xpay y.pos [], by xpay y.pos [],?_⟩
  change 20 * (Depth.D0 y.x / 10) = 2 * Depth.D0 y.x
  rlinear

omit [Request] [Design] [Forecast] in
theorem follows.swoop {c : Skein} (s : follows c x z) (h : c.Spun) :
    Swoop c.wing z x :=
  let ⟨_,_,l,e,g⟩ := s
  e.symm ▸ g.symm ▸ l.swoop h c.holds

namespace Prior
variable {c : Skein} (h : Earlier b y c)
include h

theorem climate : Climate y b := by
  cases h.ann
  have b : c.buffer = overhead y := h.buffer.trans (toll y).1
  exact ⟨c.cost, show _ ≤ overhead y by
    rlinear [b,h.spun.pattern.buffer_ge,h.spun.pattern.cost_pos], h.spun.pattern.regular⟩

theorem sizes :
    c.fee = capRate y ∨
    (c.diam = y.nextDial.Hdiam ∧ c.fee = baseRate y / 2) :=
  h.shapes.elim (fun a => .inl a.2.1)
    (Or.imp (fun a => a.2.1) (fun a => ⟨a.1,a.2.1⟩))

theorem cut : c.cut = 2 * capRate y := h.cut

theorem balcony : Balcony y b c.toCoil := by
  refine ⟨climate h,h.spun.toTuned,h.ann,?_,?_,h.side⟩
  · rcases sizes h with g|d
    · exact ((le_abs_self _).trans_lt
        ((h.spun.pattern.diam.price.high (by rlinear [g,spacing y])).abs_lt (H_exact y).low)
        |>.trans_eq (abs_of_pos (H_pos y))).le
    · exact d.1.le
  · rcases sizes h with g|d
    · rlinear [g,spacing y]
    · exact d.2.ge

theorem pitch : 20 * c.pitch = baseRate y := h.pitch.symm ▸ (pocket_fee y).2.2.2

section
variable [Jump] [Locate]

theorem above (l : Lamp c.wing x) (k : 2 * c.fee < c.cut) :
    0 ≤ b.level x :=
  (h.spun.narrow k).1.trans ((balcony h).bounds l).1

theorem step (f : follows c x z) : Step y b c x z := by
  have n := balcony h
  have s := f.swoop h.spun
  have j := n.journey s
  refine ⟨j,n.two h.roof s.lamp_stop,n.two h.roof s.lamp_start,?_,?_⟩
  · obtain ⟨_,_,l,rfl,rfl⟩ := f
    cases h.ann
    have p := h.spun.pattern.regular
    rw [Door.level_chart p l.outer,Door.level_chart p l.inner]
    exact l.shallow
  · have k := (le_kappa y (x := b.level z)).mp le_rfl
    refine (le_kappa y).mpr ⟨k.1, ?_⟩
    rcases lt_or_ge (2 * c.fee) c.cut with e|e
    · exact j.fuzzy.price (above h s.lamp_stop e) k.2
    · exact (n.price s.lamp_stop).mono (k.1.trans (h.cut.ge.trans e))

theorem leg {u v} (l : c.Leg u v) :
    v 2 ∈ field y ∧ Fuzzy (u 2) (v 2) ∧ kappa y (v 2) ≤ kappa y (u 2) := by
  cases h.ann
  have p := h.spun.pattern.regular
  rw [←Door.level_chart p l.outer,←Door.level_chart p l.inner]
  have k := step h ⟨_,_,l,rfl,rfl⟩
  exact ⟨k.child,k.fuzzy,k.kappa⟩

end

/-! ### Broad stands for pocket poses

A pocket pose can test encounters at any time in the probe,
even though the stand is anchored at time zero. Its depth price
stays fixed; at the time of the encounter we see the depth price
is sufficiently high.
-/

def stool (y : Slip) (u : K4) : Echo.Stool :=
  ⟨u 2,u 3,2 * over y,kappa y (u 2) + over y,kappa y (u 2) / 2 + over y⟩

theorem stool_stand {u : K4} (k : 2 * c.fee ≤ kappa y (u 2)) :
    Stand c (stool y u) := by
  refine stand h.spun ⟨?_,?_,?_⟩ ((le_kappa y).mp k).2 <;> dsimp only [stool]
  · rlinear [k,h.zeta]
  · rlinear [k,h.zeta]
  · rcases lt_or_ge (kappa y (u 2)) c.cut with e|e
    · right; rw [h.zeta, add_sub_cancel_right]
      exact low_kappa y (e.trans_eq h.cut)
    · left; rlinear [e,h.zeta]

variable {p : K → K4}

theorem broad (w : PoseLegit y p) (k : brushes c (b.pocketChart ∘ p)) :
    Stand c (stool y (p 0)) ∧ Set.MapsTo p delta (stool y (p 0)).rows := by
  refine ⟨stool_stand h ?_, fun _ ht => (mem_box_four.mp (w.move ht)).2.2⟩
  cases h.ann
  obtain ⟨_,l,t,ht,j⟩ := k
  have g : baseRate y ≤ kappa y (p 0 2) :=
    (le_kappa y).mpr ⟨show _ ≤ 2 * capRate y by rlinear [spacing y], w.depth⟩
  have e : kappa y (p t 2) = kappa y (p 0 2) :=
    kappa_congr y ((mem_box_four.mp (w.move ht)).2.2.1.mono (by rlinear [pocket_fee y]))
  have m := climate h
  have b : p t ∈ c.b.pocketBand :=
    Cove.band m.regular (((le_kappa y).mp (g.trans e.ge)).2.high (by rlinear [spacing y]))
  rw [← e]
  exact (le_kappa y).mpr ⟨h.spun.cut_ge.trans_eq h.cut,Bruise.depth h.spun b ⟨_,l,j⟩⟩

theorem better_pose {ω d} (w : PoseLegit y p)
    (e : ∀ t ∈ delta, High d (p t 1 - p 0 1))
    (l : ω + 2 * overhead y ≤ d)
    (k : brushes c (b.pocketChart ∘ p)) :
    Echo.Pose b c.fee c.cut c.ζ ω p := by
  cases h.ann
  obtain ⟨s,v⟩ := broad h w k
  exact ⟨w.arc, fun _ ht => s.band (v ht), ⟨_,s.plausible,v⟩,
    fun _ ht => Echo.high_az (climate h).regular (e _ ht) l⟩

theorem pose (w : PoseLegit y p) (k : brushes c (b.pocketChart ∘ p)) :
    Echo.Pose b c.fee c.cut c.ζ c.ζ p :=
  better_pose h w (fun _ ht => (mem_box_four.mp (w.move ht)).2.1)
    (by rlinear [h.zeta,pocket_fee y]) k

end Prior

/-! ## Stable scopes -/

variable {s : Scope} {A : K → KV 3} {p : K → K4}

/-- A stable zone, eligible widths. In particular we can re-base
boxes to prove a probe is valid despite the variable depth rate. -/
structure License (y : Slip) (s : Scope) : Prop where
  radial : s.radial = (fun x => kappa y x / 2)
  legit {x : K4} : x ∈ s.zone → Legit y s.toGauge (x 2)
  stay {x : K4} : x ∈ s.zone → box (s.width x) x ⊆ s.zone
  field {x : K4} : x ∈ s.zone → x 2 ∈ field y

theorem Plan.license (g : Plan y b s) : License y s := ⟨g.radial,g.legit,g.stay,g.field⟩

namespace License
variable (g : License y s)
include g

abbrev booth (y : Slip) (s : Scope) (x : K4) := box (widths y s.toGauge (x 2)) x

theorem booth_eq (x) : booth y s x = box (s.width x) x := by
  unfold Scope.width; rw [g.radial]

theorem box (w : Probe b s A p) : Set.MapsTo p delta (booth y s (p 0)) :=
  (g.booth_eq _).symm ▸ w.move

theorem box_zone (n : x ∈ s.zone) : booth y s x ⊆ s.zone :=
  (g.booth_eq _).symm ▸ g.stay n

theorem shift (n : x ∈ s.zone) (m : z ∈ booth y s x) :
    booth y s z = booth y s x := by
  have k := kappa_move (g.legit n) (mem_box_four.mp m).2.2.1
  unfold booth widths
  rw [k]
  exact box_eq m

theorem zone (w : Probe b s A p) : Set.MapsTo p delta s.zone :=
  fun _ ht => g.stay w.zone (w.move ht)

theorem boxes (w : Probe b s A p) {τ} (h : τ ∈ delta) :
    Set.MapsTo p delta (booth y s (p τ)) := by
  rw [g.shift w.zone (g.box w h)]
  exact g.box w

theorem probe (a : Fair b s.toGauge A) (n : x ∈ s.zone)
    (r : Arc p) (k : Set.MapsTo p delta (booth y s x)) :
    Probe b s A p := by
  refine ⟨a,r,g.box_zone n (k zero_mem_delta),?_⟩
  rw [← g.booth_eq,g.shift n (k zero_mem_delta)]
  exact k

theorem pose (w : Probe b s A p) : PoseLegit y p := by
  refine ⟨field_price (g.field w.zone),w.arc,fun t ht => ?_⟩
  have k := (g.legit w.zone).bounds
  obtain ⟨a,b,d,e⟩ := mem_box_four.mp (g.box w ht)
  refine mem_box_four.mpr ⟨a.mono ?_,b.mono ?_,d.mono ?_,e.mono ?_⟩ <;>
    rlinear [k,pocket_fee y,spacing y]

theorem sees (w : Probe b s A p) {X c}
    (e : Set.EqOn X (b.pocketChart ∘ p) delta)
    (h : Earlier b y c) (k : brushes c X) : c.Sees (4 * c.pitch) X := by
  cases h.ann
  refine ⟨_,Prior.better_pose h (g.pose w) (fun _ ht => (mem_box_four.mp (g.box w ht)).2.1)
      ?_ ?_,e⟩
  · rlinear [(g.legit w.zone).bounds,Prior.pitch h,spacing y]
  · obtain ⟨_,d,t,ht,k⟩ := k
    rw [e ht] at k
    exact ⟨_,d,t,ht,k⟩

theorem time (w : Probe b s A p) :
    Set.MapsTo p delta (disc s.time (p 0)) :=
  fun _ ht => box_disc ((g.legit w.zone).min_width (g.field w.zone)) (g.box w ht)

theorem sweep (m : Climate y b) (w : Probe b s A p) :
    Sweep b (overhead y) 0 p :=
  m.sweep w.arc (fun _ ht => m.band (g.field (g.zone w ht))) le_rfl
    (by rlinear [(g.legit w.zone).bounds,spacing y]) (g.time w)

end License

/-- Sufficient conditions to prepare a Plan. -/
structure Permit (y : Slip) (b : Ann K) (s : Scope) : Prop extends License y s where
  climate : Climate y b
  modest : Modest y s.toGauge
  deck {x z : K4} : x ∈ s.zone → z ∈ b.pocketBand →
    b.pocketChart x = b.pocketChart z → z ∈ s.zone
  leg {c} {x z : K4} : Earlier b y c → c.Leg x z → x ∈ s.zone → z ∈ s.zone

theorem tiny_bounds (y : Slip) :
    0 < overhead y ∧ 0 < capRate y ∧ 2.01 * capRate y + 10 * overhead y < tiny y := by
  change _ ∧ _ ∧ _ < 2.10 * capRate y
  rlinear [spacing y]

namespace Permit
open License (booth)
variable (g : Permit y b s)
include g

theorem band (n : x ∈ s.zone) : x ∈ b.pocketBand := g.climate.band (g.field n)

theorem through (w : Probe b s A p) {τ} (ht : τ ∈ delta)
    (n : x ∈ b.pocketBand) (e : b.pocketChart (p τ) = b.pocketChart x) :
    ∃ q, Probe b s A q ∧ q τ = x ∧ Set.EqOn (b.pocketChart ∘ p) (b.pocketChart ∘ q) delta := by
  have m := g.zone w ht
  let d := x - p τ
  have a : d + p τ = x := sub_add_cancel ..
  refine ⟨_,g.probe w.fair (g.deck m n e) ((Arc.const d).add w.arc) ?_,a,fun t h => ?_⟩
  · intro t h
    unfold booth
    rw [← (Peer.of_chart g.climate.regular (g.band m) n e).depth,← a]
    exact relay_box (g.boxes w ht h) d
  · exact (relay_chart g.climate.regular (g.band m) n e (g.band (g.zone w h))
      (show p t - (d + p t) = _ by rw [← a]; abel)).2

variable [ArcTheory] [ElemTheory]

theorem nudge (w : Probe b s A p) {B X}
    (r : Arc B) (r' : Arc X)
    (d : ∀ t ∈ delta, (B t,X t) ∈ disc (tiny y) (A t,b.pocketChart (p t))) :
    Trip b s B X := by
  have l := tiny_bounds y
  obtain ⟨q,h,_,e,k⟩ := (g.sweep g.climate w).perturb
    ((field_price (g.field w.zone)).high (by rlinear [spacing y]))
    (by rlinear [l]) r' (fun _ ht => High.snd (d _ ht))
  refine ⟨_,g.probe (g.climate.fair_nudge g.modest w.fair r
    (fun _ ht => (High.fst (d _ ht)).mono (by rlinear [l]))) w.zone h ?_,e.symm⟩
  intro t ht
  rw [← g.shift w.zone (g.box w ht)]
  intro i
  exact ((k _ ht).apply i).mono ((g.modest.max_width _ _).trans (by rlinear [l]))

theorem visits {X} (k : Trip b s A X) : Visits y b s A X := by
  obtain ⟨p,w,e⟩ := k
  have l := (g.legit w.zone).bounds
  refine ⟨w.fair,?_,fun ht => ⟨_,g.zone w ht,(e ht).symm⟩,
    ?_,?_,?_,g.sees w e⟩
  · exact (g.climate.chart.hol _ (g.band w.zone) w.arc
      (fun _ ht => disc_anti (by rlinear [l,spacing y]) (g.time w ht))).congr e.symm
  · intro r t ht
    rw [e ht,e zero_mem_delta]
    exact (g.climate.admit_pair
      (Sight.of_pocket g.climate.regular (g.band w.zone))
      (Sight.of_pocket g.climate.regular (g.band (g.zone w ht)))
      ((High.apply (g.time w ht) 3).mono (by rlinear [l,toll y,spacing y])) r).symm
  · intro _ _ ht n a
    obtain ⟨_,v,d,i⟩ := g.through w ht n ((e ht).symm.trans a)
    exact ⟨_,v,d,e.trans i⟩
  · intro _ _ r r' d
    exact g.nudge w r r' (fun t ht => (show X t = b.pocketChart (p t) from e ht) ▸ d _ ht)

theorem plan : Plan y b s where
  radial := g.radial
  legit := g.legit
  field := g.field
  band := g.band
  patch n := ⟨fun | ⟨_,m,e⟩ => g.deck m n e, fun h => ⟨_,h,rfl⟩⟩
  level := by
    rintro _ ⟨_,n,rfl⟩
    rw [Door.level_chart g.climate.regular (g.band n)]
    exact g.field n
  stay := g.stay
  wide h z d := (g.visits ((g.visits (.const 0 h)).nudge (.const _) (.const z)
    (fun _ _ => High.pair mem_disc_self d))).patch zero_mem_delta
  pose := g.pose
  leg := g.leg
  visits := g.visits

end Permit

/-! ### Day and warm -/

theorem safeFloor (y) {f} (hf : 0 < f) (k : Low (2 * capRate y) f) :
    Safe y {x | Fuzzy f x} where
  up h := Fuzzy.trans h
  close x h z d := by
    have a : Fuzzy f x := h.2
    have b : Low (kappa y x) x := by
      rcases (kappa_le y x).eq_or_lt with e|e
      · rw [e]; exact a.low hf.le k
      · exact low_kappa y e
    have g : _ + extra y ≤ warmRate y x := le_max_right ..
    exact a.trans ((Fuzzy.refl x).perturb_right b
      (High.mono d (show kappa y x ≤ warmRate y x + kappa y x / 2 by
        rlinear [g,extra_pos y])))

variable [Jump] [Locate]

theorem day_permit (m : Climate y b) {T B} (d : Day y T B) :
    Permit y b (dayScope y T B) where
  radial := rfl
  legit _ := d.legit _
  stay n _ h := field_move n (d.legit _) (h 2)
  field n := n
  climate := m
  modest := d.modest
  deck n k e := show _ ∈ field y from
    (Peer.of_chart m.regular (m.band n) k e).depth ▸ n
  leg h l _ := (Prior.leg h l).1

theorem warm_permit (m : Climate y b) {S} (ok : Safe y S)
    (h : s ∈ warmOn y S) : Permit y b s := by
  obtain ⟨a,k,rfl⟩ := h
  have w := modest_warm y k
  refine ⟨⟨rfl,fun n => w.legit ((le_max_right ..).trans n.2),?_,fun n => n.1.1⟩,m,w,?_,?_⟩
  · intro x n z d
    have p : z 2 ∈ disc (warmWidths y (x 2) 2) (x 2) :=
      disc_anti (add_le_add n.2 le_rfl) (d 2)
    obtain ⟨g,e,_⟩ := warm_stable n.1.1 p
    exact ⟨⟨g,ok.close _ n.1 p⟩,e.trans_le n.2⟩
  · intro x z n d e
    change z 2 ∈ field y ∩ S ∧ warmRate y (z 2) ≤ a
    rw [← (Peer.of_chart m.regular (m.band n.1.1) d e).depth]
    exact n
  · intro _ _ _ h l n
    obtain ⟨g,f,k⟩ := Prior.leg h l
    refine ⟨⟨g,ok.up n.1.2 f⟩,le_trans ?_ n.2⟩
    exact max_le_max le_rfl (add_le_add (by gcongr) le_rfl)

/-! ## Hearing earlier chords

Through a short ping we use **fixed** gap to pass from observation
to input. We do not need the child to have nonzero weight throughout;
it suffices to have one time of nonzero weight, and we anchor there.

For transporting boxes, Y price is fixed. The child x-price needn't
be the same as the observation x-price: paying using depth variation
and the known gap, we can afford whatever x-price is asked at child.
The key is the depth price comparison even if both are over the base
depth price of the chord — then we're so shallow that we have
the sharp gap.
-/

namespace Prior
open Geo.Echo License

variable {c : Skein} {B : Type} {E : Move B} {H : ℝ} {d : Stool} {m : Ping}
variable (h : Earlier b y c)
include h

theorem pair_cost (e : Tight c E H d m) (r : x ∈ d.rows) {k} (a : m.weight x k ≠ 0) :
    kappa y (m.child x k 2) ≤ kappa y (x 2) ∧
    kappa y (m.child x k 2) ≤ H + c.fee := by
  have g := (leg h (e.legal r a)).2.2
  refine ⟨g,le_of_not_gt (fun gt => ?_)⟩
  have u := price_kappa y (m.child x k 2)
  have t := h.spun.pattern
  have l : LapEq c.diam (m.child x k 2) 0 :=
    .of_high (by rw [sub_zero]; exact u.high (by rlinear [e.le_gap,gt])) t.diam.low
  have i := (e.gap r a (.inr (by kshore [t.diam_pos,l]))).2
  exact i.low ((u.sub ((price_kappa y _).mono g)).high gt)

variable [ArcTheory]

theorem listen (e : Tight c E H d m)
    (st : Stand c d) (g : Plan y b s) (w : Probe b s A p)
    (rows : Set.MapsTo p delta d.rows) {τ k} (t : τ ∈ delta) (a : m.weight (p τ) k ≠ 0) :
    Probe b s A (fun t => m.child (p t) k) := by
  have r := rows t
  have v := st.rates h.spun
  have j := e.le_gap
  have l := (e.ride (Ping.awake r a)).flight v
  have u := (e.exact_price r a).price
  have n := g.license.zone w t
  refine g.license.probe w.fair (g.leg h (e.legal r a) n)
    (l.hol_rows (u.mono j) w.arc (fun _ ht => v.wide (rows ht))) ?_
  intro t' ht
  have r' := rows ht
  obtain ⟨b₀,b₁,b₂,b₃⟩ := mem_box_four.mp (g.license.boxes w t ht)
  have kprice := field_floor (g.field n)
  have ta : s.time ≤ s.ang := by rlinear [(g.legit n).bounds,extra_pos y]
  have ve := l.variation (v.wide r) (v.wide r') b₂ b₃ j u
  rw [sub_sub_sub_comm] at ve
  have dr := ve.mono (q := s.ang) (by rlinear [kprice,base_pos y,v.lt,j])
  have pay (i) {w} (wa : w ≤ s.ang) (bw : High w (p t' i - p τ i)) :
      High w (m.child (p t') k i - m.child (p τ) k i) := by
    rw [← sub_add_cancel (_ - _) (p t' i - p τ i)]
    exact ((dr.apply i).mono wa).add bw
  exact mem_box_four.mpr ⟨pay 0 ta b₀, pay 1 ta b₁,
    (l.variation_x (v.chord r) (v.chord r') b₂ b₃ j u).mono
      (by rlinear [pair_cost h e r a,j]), pay 3 le_rfl b₃⟩

variable [FlowTheory]

theorem hears (t : Tender c E H) : Hears y b c E where
  congr _ _ {_ _ _} hf hg k := t.congr _ _ hf hg (fun _ l _ => k _ l)
  arc_mul {_ _ X} i u {_} g w hf test := by
    cases h.ann
    obtain ⟨p,w,eq⟩ := w
    apply t.or_dark
    rintro ⟨t',ht',_,l,a⟩
    rw [eq ht'] at a
    obtain ⟨st,v⟩ := broad h (g.pose w) ⟨_,l,_,ht',a⟩
    obtain ⟨m,e⟩ := t.ping st
    refine ((FlowTheory.mobile e.toSpec).arc_mul i u w.arc v hf ?_).congr ?_
    · rintro k ⟨τ,ht,a⟩
      exact test _ (listen h e st g w v ht a).trip ⟨_,ht,_,_,e.legal (v ht) a,eq ht,rfl⟩
    · intro t ht
      exact congrArg (fun x => u t * E (i t) _ x) (eq ht).symm

theorem hops [Geo.Echo] : Hops y b c where
  step := step h
  hears e :=
    let ⟨_,t⟩ := e.tender h.spun
    hears h t
  pose := pose h
  climate := climate h

end Prior

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
