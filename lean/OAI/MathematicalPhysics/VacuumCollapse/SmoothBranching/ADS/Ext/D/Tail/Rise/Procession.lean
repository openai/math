module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastAwake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DTailRiseSettlement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierErosion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Castoff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Tray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Energy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot

/-!
# Credentials at renewal

Motion and geometry of the wings in the short-chord and glider
sectors and the guest give access to the orbital WKB calculation in
the wake. They also permit the key comparisons through the mix.

* State the year-wiring conditions (`Picnic`).
* Derive the key geometric inputs from how those years are laid out
  (`Tide` etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Rise

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Doors

/-!
# Weather for renewal

Reduce to a packet-by-packet problem.
-/

section

open ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Crown Geo Geo.Echo Pen.Glass

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

abbrev toll := Toll.base (y).year
abbrev probes := Passport.plus toll cloud.rays

omit [Aperture] [Vista] in
theorem paid : toll.Valid (y).year (y).year.uThin :=
  Toll.base_thin _

theorem probes_valid : Tabs.Weather.Valid probes :=
  (Tabs.iso_valid _).union cloud.rays_valid

/-- Clearance for moves. -/
def Ride (r : Sky → DSL.Ruling) : Prop :=
  (∀ a, Made (r a)) →
  ∀ m : DSL.Move, m.Legal toll.wide → cloud.Wish (rideOp r m)

/-- A packet also has angular primitives which must agree in all
poses over the wake. -/
structure Clear (p : Portfolio (Fin 3)) (i : Year.Cell) : Prop where
  ride (e) : Ride (p.ruling i e)
  glass (j) (a b : Sky) (x ξ) : x ∈ wake → ExactPrice 0 ξ →
    ((p.lobby a).glass i).χ j (x,ξ) = ((p.lobby b).glass i).χ j (x,ξ) ∧
    ((p.lobby a).glass i).I j (x,ξ) = ((p.lobby b).glass i).I j (x,ξ)

variable [Cast] [Hand] [NomNow] [NomNext]
variable [T.Glide.Early] [RSky.Lamp] [Relay.Press] [T.Disk.Engine]

theorem costs (h : Price 0 hall.lam) : orbit.Costs where
  mile := ⟨page, stepYear⟩
  toll := paid
  fee := by change (y).year.x * _ ≤ (y).year.charge; price_tail []
  inWidth := by change _ * (y).year.charge ≤ (y).x * c 99.4; price_tail []
  width := by change _ * ((y).x * c 99.4) ≤ (y).x * c 99.7; price_tail []
  outWidth := by change (y).x * c 99.7 ≤ (y).year.x * _; price_tail []
  lambda := h

variable [Widget] [Relay.Head] [E.Size] [G.Office]

abbrev tour :=
  Diploma orbit.plan orbit.m toll probes orbit.file
    (fun j _ => G.Office.geo steady j)

abbrev currentFile := folio current .full
abbrev aheadFile := folio ahead .lite

/-- Credential in both years. -/
structure Carrying : Prop where
  diploma : tour
  earlier : Earlier probes toll steady aheadFile later
  credible : steady.Credible
  now (i) : i ∈ now → Clear currentFile i
  ahead (i) : i ∈ later → Clear aheadFile i
  guest (j) : Ride (fun _ => G.Office.geo steady j)
  wage {f} : G.Wax steady f → cloud.tape 0 (fun _ a => f a.2)

namespace Carrying

variable (k : Carrying)
include k

theorem all (s) {i} (hi : i ∈ orbit.plan.cells s) :
    Clear (orbit.file s) i := by
  cases s
  · exact k.ahead i hi
  · exact k.now i hi

theorem clear [DSL.ChartTheory] : orbit.path.Clear (β := Unit) Prod.snd := by
  constructor
  · exact fun _ h => h.elim
  rintro _ ⟨c,m,hm,rfl⟩
  have q : DSL.Palette.Quality toll.charge toll.charge toll.fee
      ⟨0, (orbit.terrain.palette toll c).rule⟩ := by
    cases c using orbit.plan.colorCases with
    | pen i e =>
      rw [Terrain.palette_pen]
      exact ((k.diploma.valid _).admitted i.mem e).quality
    | guest j =>
      rw [Terrain.palette_guest]
      exact (k.diploma.guest j).quality
  have a : DSL.Palette.Quality toll.charge toll.charge toll.fee
      ⟨toll.wide, (orbit.terrain.palette toll c).rule⟩ :=
    { q with band := paid.wide_nonneg }
  exact a.vision.normal_act hm

variable [SlideTheory]

theorem move {f} (h : f ∈ orbit.path.move) : cloud.Wish f := by
  obtain ⟨c,m,hm,rfl⟩ := h
  cases c using orbit.plan.colorCases with
  | pen i e =>
    rw [Terrain.palette_pen]
    have q := (k.diploma.valid _).admitted i.mem e
    exact (k.all _ i.mem).ride e (SlideTheory.palette q.quality ()) m hm
  | guest j =>
    rw [Terrain.palette_guest]
    exact k.guest j (SlideTheory.palette (k.diploma.guest j).quality ()) m hm

variable [Tabs.Theory] [Pen.Glass.Theory] [Press]

theorem weather [DSL.ChartTheory] (r : Ready) (hl : Price 0 hall.lam) :
    orbit.Weather cloud.tape := by
  have v := valid r
  have air (f) (h : Tabs.Air probes f) : orbit.air cloud.tape f := by
    have u := h.uniform Set.subset_union_left
    exact ⟨⟨fun | () => u.lifts, v.cool (h.sub Set.subset_union_right)⟩, u⟩
  exact {
    toCosts := costs hl
    aura := k.diploma.aura
    earns := k.diploma.deserves
    solid := (k.diploma.firm paid.balanced probes_valid).mono air
    credible := k.credible
    wage := k.wage
    sky _ h a b e x hx := h.2.axial x hx a b e.1 e.2
    bank := v.bank k.clear (fun _ h => h.elim) (fun _ => k.move) _
    zone := r.wake_room.mono (show _ ≤ (y).year.charge by price_tail [])
    spike := by
      rintro _ (⟨⟨i,j⟩,rfl⟩ | ⟨⟨i,j⟩,rfl⟩) a b _ x hx ξ hξ <;>
        have g := (k.all _ i.mem).glass j a b x ξ hx hξ
      exacts [congrArg KC.ofK g.1, congrArg KC.ofK g.2]
    portrait i e h := by
      have t := k.earlier.terrain (v := orbit.file) paid (p := orbit.plan)
        rfl (fun j _ => G.Office.geo steady j) false (c := i.seat.wing e)
        (i.lt_guest_iff.mpr h)
      exact t.mono (fun _ => air _) le_rfl Set.Subset.rfl (fun _ _ _ _ => Set.Subset.rfl) le_rfl
  }

end Carrying
end

/-! ## Probes of the nominal -/

section

open ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Geo
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

structure Quiet (g : K → Cloth K) : Prop where
  ready : Ready
  healthy (v x) : Healthy (g v x)
  near (v x) : |hall.level x| ≤ 1000*(y).dial.a → g v x = hall.ann.gCart x

namespace Quiet
variable {g : K → Cloth K} (h : Quiet g)
include h

theorem cart (a : Sky) (x) (hx : |hall.level x| ≤ 1000*(y).dial.a) :
    Passport.base g a x = hall.ann.gCart x := by
  have b := Door.tube h.ready.ann (hx.trans (le_trans (by doors [lengths]) h.ready.quiet_gap))
  change a.turn.mᵀ * g _ (a.turn.pos x) * a.turn.m = _
  rw [h.near, J.Eye.turn_gCart h.ready.ann.toRegular b, ←mul_assoc a.turn.mᵀ,
    ←mul_assoc, mul_assoc, a.turn.orth, one_mul, mul_one]
  rwa [Sky.turn, Rotate.Iso.pos_az_eq, h.ready.time, h.ready.rot]

end Quiet

/-- What happens on a probe using the wake widths? -/
structure Sailing (x : K → K4) : Prop where
  arc : Arc x
  zone : Set.MapsTo x delta wake
  width : Set.MapsTo x delta (disc footing (x 0))

theorem sailing [ArcTheory] (r : Ready) {q}
    (hq : q ∈ cloud.rays) :
    ∃ a : K → Sky × K4, q = Tabs.ray a ∧ Sailing (fun t => (a t).2) := by
  obtain ⟨_,p,d,hp,seen,fee,rfl⟩ := hq
  have C := Spring.chart r.ann
  have f : Set.MapsTo p delta (disc (3*footing + footing) (p 0)) := by
    intro t ht
    have test := sits r seen
    refine high_pi_iff.mpr fun i => (fee ht i).mono ?_
    fin_cases i
    · change _ ≤ window.mt d; price_tail [rates test.range]
    · change _ ≤ window.mt d; price_tail [rates test.range]
    · change _ ≤ window.mx d; price_tail [rates test.range]
    · change _ ≤ window.my d; price_tail [rates test.range]
  exact ⟨_, rfl, C.hol _ seen.1 hp fun _ ht =>
    disc_anti (le_add_of_nonneg_right footing_pos.le) (f ht),
    fun _ ht => (row r seen ⟨fee ht 2, fee ht 3⟩).2.1,
    fun _ ht => C.mapsTo_disc seen.1 footing_pos.le (f ht)⟩

namespace Quiet
variable {g : K → Cloth K} (h : Quiet g)
include h
variable [ArcTheory]

theorem solid {q} (hq : q ∈ cloud.rays) :
    Tabs.Solid q.scale (fun i => Passport.base g (q.visit i).1 (q.visit i).2) := by
  obtain ⟨a,rfl,x⟩ := sailing h.ready hq
  let f := fun t => Passport.base g (a t).1 (a t).2
  have zone {t} (ht : t ∈ delta) : |hall.level (a t).2| ≤ 1000 * (y).dial.a := by
    have hz := bounds (x.zone ht).1
    rw [abs_of_pos hz.1]
    doors [hz, lengths]
  have exact (t) (ht : t ∈ delta) : ExactPrice 0 (f t).det := by
    rw [show f t = g 0 (a t).2 from (h.cart _ _ (zone ht)).trans (h.near _ _ (zone ht)).symm]
    have hh := h.healthy 0 (a t).2
    exact ⟨by simpa only [mul_zero] using hh.price.detZ, hh.det_low⟩
  have arc : Arc f :=
    (h.ready.ann.cart_reg.hol _ (h.ready.tube (x.zone zero_mem_delta).1) x.arc x.width).congr
      (fun _ ht => (h.cart _ _ (zone ht)).symm)
  refine ⟨arc.entry, 0, exact 0 zero_mem_delta, ?_, fun _ he => he.elim⟩
  intro i hi
  rw [zero_add]
  exact arc.detZ.high_sub (fun t ht => (exact t ht).price) hi zero_mem_delta

end Quiet

end

/-!
# Who can reach the angular wake?

Short-chord pens, the glider wings, and the role of the wake
boundary through both years. In particular: every motion contributing
to vacuum or optical comparison on this region is answerable using
only this region, with a pen-width buffer. This works for the Wake
rather than a renewal window that is too shallow to contain the
lip reach.

Taper test too: we track possible cost of the missing divergence
cancellation (see Settlement).
-/

section
open ZoomCalc Stage Silo Stage.Scenario Nebula Scope Geo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-! ## Short chords -/

variable {w : Wing K} {f : Sounding} {k : Row}

theorem dark_short (h : Tide hall.ann (y).dial f k false w)
    (hl : k ≠ .lip) : Dark w wake := by
  apply h.dark_shady
  cases k
  · exact (hl rfl).elim
  · norm_num [Row.rung]
  · norm_num [Row.rung]
  · norm_num [Row.rung]

theorem short_now (rdy : Ready) (h : Tide hall.ann (y).dial f k false w) :
    Fenced w wake ∧ Whole w wake := by
  by_cases hl : k = .lip
  · subst k
    refine ⟨h.fenced_shady rdy.weather (fun _ => .inl (by dsimp only [basin,window]; doors [lengths])) ?_,
      (h.whole_tier_zero rfl (by dsimp only [basin,window]; doors [lengths])).sub (fun _ hx => hx.1.1)⟩
    change 1.01 * (20 * (y).dial.a) ≤ _
    dsimp only [basin,window]; linarith only [(y).scale.a_pos]
  · exact ⟨(dark_short h hl).fenced, (dark_short h hl).whole⟩

theorem short_next (rdy : Ready) (h : Tide hall.ann (z).dial f .high true w) :
    Fenced w wake ∧ Whole w wake := by
  refine ⟨?_, (h.whole_above (by dsimp only [basin,window]; doors [lengths]) (fun _ => ?_)).sub (fun _ hx => hx.1.1)⟩
  · intro x x' sw hx
    refine ⟨h.fenced_strip (by simp) ?_ sw hx.1, fun g => hx.2 ?_⟩
    · change 1.01 * (z).dial.Hdiam ≤ _
      dsimp only [basin,window]; doors [lengths]
    · obtain ⟨Y, X, ⟨v, hv, rfl, rfl⟩, ⟨u, hu, rfl, rfl⟩, gap⟩ :=
        (h.swoop sw).surf.angle
      rw [Dial.admit_chart rdy.ann hv] at g
      rw [Dial.admit_chart rdy.ann hu]
      exact g.perturb (y).scale.Δ_pos.le (y).scale.Δ.low
        (((rdy.next_weather.chord_high.of_abs_le (gap.trans (le_abs_self _)))).mono (by price_tail []))
  · rw [shoal, ite_eq_left ⟨rfl,rfl⟩]
    dsimp only [basin,window]; linarith only [(z).scale.W_pos]

/-! ## A wings -/

theorem radius (rdy : Ready) :
    ∀ x ∈ wake, hall.level x ≤ 100*(y).dial.Hdiam := by
  intro x hx
  have h : 20*(y).dial.a ≤ (y).dial.Hdiam := rdy.weather.diam_le .lip
  doors [bounds hx.1, h]

theorem inland_fenced
    (h : Relay.Fly.Inland hall.ann (100*(y).dial.a) (y).dial w) :
    Fenced w wake := by
  intro x x' sw hx
  have m : hall.level x ≤ 100*(y).dial.a := by doors [bounds hx.1]
  refine ⟨region.mpr ?_, h.admit sw m (by norm_num) (by norm_num) hx.2⟩
  have e : hall.level x' = hall.level x := (h.level sw).resolve_right
    fun bad => not_lt_of_ge m bad.2
  rw [e]
  exact region.mp hx.1

theorem long_now (rdy : Ready) (h : Relay.Fly.Tide hall.ann (y).dial w) :
    Fenced w wake ∧ Whole w wake := by
  constructor
  · intro x x' sw hx
    have m := radius rdy x hx
    refine ⟨region.mpr ?_, h.admit sw m (by norm_num) (by norm_num) hx.2⟩
    have e : hall.level x' = hall.level x := by
      rcases h.level sw with e | bad
      · exact e
      · exact False.elim <| not_lt_of_ge bad.2
          (lt_of_le_of_lt m <| mul_lt_mul_of_pos_right (by norm_num) (y).scale.Hdiam_pos)
    rw [e]
    exact region.mp hx.1
  · intro q hx light shine
    exact h.canvas q light shine (radius rdy _ hx)
      (fun n => hx.2 (n.mono (y).scale.Δ_pos.le (by norm_num)))

section
variable [RSky.Lamp] [Cast] [Hand] [NomNext]

theorem long_next {v : K} {s : Stave K} {prev}
    (h : Relay.Fly.HighTide ahead v s prev)
    (hp : prev (y).dial)
    (hn : Warden.Near hall (y).X NomNext.g)
    (e) :
    Fenced (s.wing e) wake ∧ Whole (s.wing e) gold := by
  have m := h.inland (r := 100 * (y).dial.a) (by doors [lengths])
    (fun x hx => hn v x (by rw [lip_eq]; exact hx.trans (by
      linarith only [(y).scale.a_pos]))) hp e
  refine ⟨inland_fenced m.1, ?_⟩
  intro q hx light shine
  let x := (s.wing e).chart.pos q
  have hw := reaches hx.1
  by_cases t : 0.34 * (z).dial.Hdiam ≤ hall.level x
  · exact m.2 q light shine (by change hall.level _ ≤ _; doors [bounds hw.1])
      t (fun n => hw.2 (n.mono (y).scale.Δ_pos.le (by norm_num)))
  have ap : ¬ (z).dial.Admit hall.ann 400 x :=
    hx.2.resolve_left (fun f => t (by doors [f, lengths]))
  exact (h.tide e).canvas q light shine
    (show hall.level x ≤ 100 * (z).dial.Hdiam by doors [lt_of_not_ge t, lengths])
    (fun n => ap (n.mono (z).scale.Δ_pos.le (by norm_num)))

end

end

/-! ## The guest as an innocent participant -/

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Geo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [NomNow]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

variable [T.Glide.Early] [RSky.Lamp]

theorem hold (x) (hx : x ∈ wake) (x') (s : Step steady x x') :
    x' ∈ wake := by
  have h : hall.level x' ≤ 10 * (z).dial.W := by
    rw [dial_step]
    exact (le_abs_self _).trans s.child
  refine ⟨region.mpr ⟨?_, by doors [h,lengths]⟩, fun g => hx.2 ((s.admit _).mpr g)⟩
  by_cases low : hall.level x' ≤ 0.19e-6 * (z).dial.W
  · rw [dial_step] at low
    exact ((region.mp hx.1).1).trans (Fuzzy.of_le (s.shallow low))
  · doors [lt_of_not_ge low,lengths]

theorem cold : wake ⊆ steady.cold := by
  intro x hx e he
  change _ * (y).nextDial.W ≤ hall.level x
  rw [←dial_step]
  have j := K.real_strictMono.monotone he.le
  rw [map_zero] at j
  exact (mul_le_mul_of_nonneg_right (by linarith) lengths.1.le).trans (bounds hx.1).2.1

theorem fee : steady.fee ≤ wage.w :=
  steady.fee_le.trans (show (y).f ≤ (z).year.x * c 191 by price_tail [])

theorem tag : Scope.width y ≤ steady.priceTag := by
  change _ ≤ (y).f * (db (y).page * _)
  price_tail []

variable [Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [E.Size] [G.Office] [Gallery] [G.Broker]
variable [Pen.Press]

theorem guest_pair [Pen.Chief] (r : Ready) (l : Price 0 hall.lam) (p) :
    Invoice.Entry.Pair (localW p) wake guest guest := by
  have h := Gallery.get.credible.priceList
  have w := r.wake_room.mono tag
  refine .refl (h.firm fee l.ofK w (fun x x' m hx => hold x hx x' (Gallery.get.step m)))
    (.inl (h.lit fee ?_))
  have pos : 0 ≤ steady.priceTag := (show 0 ≤ Scope.width y by price_tail []).trans tag
  exact wage.loc_wide (fun _ h => Plate.disc_subset_fullBand h pos) w p

theorem guest_clean {U q} (t : Tier U q) : guest.Clean wage U q :=
  Gallery.get.credible.priceList.recovery _ _ fee (t.wide.mono tag)
    (fun _ hx => cold (t.region hx.1)) _

end

/-! ## Short chambers -/

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Geo
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

abbrev trickle := (y).x

theorem reserve {ζ} (r : Ready) (hle : ζ ≤ trickle / 100)
    (ℓ p d) (h : cloud.sees p d) (_ : 2*ℓ ≤ d) :
    ζ+2*footing ≤ cloud.t d ∧ d+ζ ≤ cloud.rx d ∧ d/2+ζ ≤ cloud.ry d := by
  have hi : 100*(trickle/100 + 2*footing) ≤ d := by price_tail [rates (sits r h).range]
  dsimp only [cloud, window]
  refine ⟨?_,?_,?_⟩ <;> linarith only [hle,hi,footing_pos,(sits r h).pos]

omit [Aperture] [Vista] in
theorem yaw :
    (y).yaw ≤ trickle / 100 ∧ (z).yaw ≤ trickle / 100 := by
  constructor <;> price_tail []

variable [Widget] [Relay.Press] [T.Disk.Engine]

/-- Wing requirement by year. -/
def Tip (q : Survey) (i : Year.Cell) : Wing K → Prop :=
  if q.mild then Fast i else Slow i

structure Whisk (b : Brochure) (q : Survey) : Prop where
  quiet : Quiet b.nom
  ringlet : b.hall.ann = cloud.b
  yaw : b.slip.yaw ≤ trickle / 100
  rent : 10 * (toll.wide + 2*toll.η) ≤ b.slip.yaw
  tip {a} : a ∈ inner (all b q) → ∀ e,
    Tip q a ((b.vintage.stave q.mild a).wing e)

namespace Whisk

variable {b : Brochure} {q : Survey} {a : Year.Cell} (w : Whisk b q)
include w

theorem raw (ha : a ∈ inner (all b q)) (v e) :
    Tip q a ((b.stave q a v).wing e) := by
  rw [stave_inner ha]; exact w.tip ha e

theorem wide : toll.wide ≤ b.slip.yaw / 10 := by linarith only [w.rent, paid.η_pos]

theorem extra : toll.wide + 2*toll.η ≤ b.slip.yaw := by
  linarith only [w.rent, paid.η_pos, paid.wide_nonneg]

variable (l : Wiring b.vintage) (ha : a ∈ inner (all b q)) [Warrant]
include ha

theorem leg (e p q') (m : (l.skein q.mild a e).Leg p q') :
    cloud.b.pocketChart p ∈ wake → cloud.b.pocketChart q' ∈ wake := by
  rw [←w.ringlet]
  have s := l.stamp q.mild (inner_cell ha)
  have g := m.swoop (s.spun e) (s.holds e)
  have h := w.tip ha e
  unfold Tip at h
  split at h <;> exact h.fenced g

variable [Relay.Head]

omit w [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Desk] [Desk.Compact] [Scenario] in
theorem placed :
    Posted l.toLayout q.mild a ((folio b q).stave a) := by
  change Posted _ _ _ (Passport.stave (b.stave q a))
  rw [stave_inner ha]
  exact (l.stamp q.mild (inner_cell ha)).sky

/-- Brightness only at the chord range — the trigger for sharper
estimates in Wx. -/
theorem cost (e i x) (_ : x ∈ wake)
    (h : Stave.Bright ((((folio b q).stave a i).wing e).chart.pad x)) :
    Price (2 * (l.skein q.mild a e).fee) (cloud.b.level x) := by
  rw [←w.ringlet]
  obtain ⟨lo,hi⟩ := ((l.stamp q.mild (inner_cell ha)).bound
    ((placed l ha).holds i e) (bright_pos h)).1
  have d := b.slip.diam_price (Geo.row a)
  have price : Price (2 * (Geo.row a).fee b.slip) (1.2 * (Geo.row a).diam b.slip.dial) :=
    by ezprice [d]
  refine price.of_abs_le (le_trans (abs_le.mpr ⟨le_trans ?_ lo, hi⟩) (le_abs_self _))
  linarith only [b.vintage.slip.diam_pos (Geo.row a)]

end Whisk

def Shoal (v : Vintage) (crop : Bool) : Prop :=
  ∀ {a}, a ∈ v.cells → ∀ e, ∃ f, Tide v.ann v.dial f (Geo.row a) crop
    ((v.stave crop a).wing e)

variable [T.Glide.Early] [RSky.Lamp] [Cast] [Hand]

theorem whisk_now [NomNow] [Warden.Archive] [Warden.Now]
    (r : Ready) (s : Shoal current.vintage false) : Whisk current .full where
  quiet := by
    have gap : (y).old < (y).x := by
      rw [cutY.rate]
      exact lt_mul_of_one_lt_right cutY.old_pos (Nat.one_lt_cast.mpr (y).oldPage.one_lt_ratio)
    have price : (y).oldX ≤ (y).X := by
      change mon (-(y).old) ≤ mon (-(y).x)
      exact ((le_abs_self _).trans_lt ((Price.mon _).high (neg_lt_neg gap)).abs_lt_mon).le
    refine ⟨r, Warden.Now.paid.healthy, fun v x hx => Warden.Now.near v x (hx.trans ?_)⟩
    rw [← lip_eq]
    have p : 0 < (y).oldX := mon_pos _
    gcongr
    norm_num
  ringlet := rfl
  yaw := yaw.1
  rent := yaw_limit (v := current.vintage) ⟨cutY.page,cutY.old_pos,cutY.rate⟩ paid le_rfl
  tip {a} ha e := by
    obtain ⟨_,t⟩ := s (inner_cell ha) e
    obtain ⟨u,v⟩ := short_now r t
    refine ⟨u,v,fun n => dark_short t (fun h => n (.inl ?_))⟩
    unfold Geo.row at h
    rw [Geo.isLip,decide_eq_true_eq]
    split_ifs at h with g b
    exact ⟨Fin.ext g,b⟩

omit [T.Glide.Early] in
theorem whisk_ahead [NomNext] [TrayBed] [Warden.Next]
    (r : Ready) (s : Shoal ahead.vintage true) : Whisk ahead .lite where
  quiet := ⟨r, Warden.Next.paid.healthy, fun v x hx => Warden.Next.near v x (hx.trans (by
    rw [lip_eq]
    doors [lengths]))⟩
  ringlet := rfl
  yaw := yaw.2
  rent := (MarginD.lite («z» := ahead) ⟨cutZ.page,cutZ.old_pos,cutZ.rate⟩ step paid
    (by change _ ≤ (y).year.charge; price_tail []) ⟨paid.η_pos.le,le_rfl⟩).limit
  tip ha e := by
    obtain ⟨_,t⟩ := s (inner_cell ha) e
    rw [inner_high ha rfl] at t
    obtain ⟨u,v⟩ := short_next r t
    exact ⟨u,v.sub (fun _ hx => reaches hx.1), fun _ => v⟩

end

/-! ## All the wages -/

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

private theorem bottom [Zoom] [Desk] [Desk.Compact] [Scenario]
    (r : Ready) {x : K4} (hx : x ∈ window.zone) :
    Hall.radius x < 5 - (y).X⁻¹ := by
  obtain ⟨l, m⟩ := r.ann.locus (r.tube (bigger hx))
  have i : (y).X⁻¹ ≤ 1 := by
    change (mon (-(y).x))⁻¹ ≤ _
    rw [←mon_neg, neg_neg]
    rw [←mon_zero]
    exact ((le_abs_self _).trans_lt ((Price.mon _).high (y).pos).abs_lt_mon).le
  suffices Hall.radius x < 4 by linarith
  have c : Hall.radius x ^ 2 = AxK.cylrad x ^ 2 + x 3 ^ 2 := by
    change K.sqrt (Hall.spatialPart x ⬝ᵥ Hall.spatialPart x) ^ 2 = _
    simp only [dotProduct, Fin.sum_univ_three, Hall.spatialPart, ← sq]
    rw [K.sq_sqrt (by positivity), AxK.cylrad, K.sq_sqrt (by positivity)]
    rfl
  nlinarith [abs_lt.mp l, abs_lt.mp m]

variable [Cast] [TrayBed] [NomNow] [NomNext]
variable [Warden.Home] [Warden.Tray] [Warden.Entry] [Warden.Next]
variable [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
variable [E.Size] [G.Maker] [T.Glide.Early] [RSky.Lamp]
variable [TrayPlate] [TrayCoat] [J.Anchor.Oracle] [J.Trainer.Lease] [Castoff]

theorem buffer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Buffer where
  ready := Warden.Entry.budget.regular
  width := Warden.Tray.paid.width
  symm := Warden.Tray.paid.symm
  period v x s t hs := Warden.Tray.paid.time hs v x
  axial v x hx := Castoff.axial v x
    (by rw [collar_eq]; doors [lengths, bounds hx])
    (by doors [lengths, bounds hx])
  wx v p hp hx d hd := by
    have t : Test p d := ⟨Warden.Entry.budget.regular,hp,hx,hd⟩
    refine (Castoff.wx v p hp (by rw [collar_eq]; doors [lengths, t.bounds])
      (by doors [lengths, t.bounds]) d hd).mono
      (Set.prod_mono (disc_anti (by price_tail [])) (box_anti ?_))
    intro i
    fin_cases i <;> exact mul_le_mul_of_nonneg_right (by norm_num) t.pos.le
  near v x hx := by
    rw [← Warden.Next.near v x ?_, ← neg_sub]
    · exact ((Warden.Next.pair v x).mono (by price_tail [])).neg
    rw [lip_eq, abs_of_pos (bounds hx).1]
    doors [bounds hx, lengths]

theorem makeIngress : Ingress where
  buffer _ := buffer

variable [Foyer.Seal] [Bowl.InTab] [T.Fill.Entry]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem fabric : Fabric where
  toBuffer := buffer
  gross := Warden.Tray.paid.toGross
  healthy := Warden.Tray.paid.healthy
  now v x := (Warden.Tray.pair v x).mono (by price_tail [])
  ahead v x := by rw [←neg_sub]; exact ((Warden.Next.pair v x).mono (by price_tail [])).neg
  near_next := Warden.Next.near
  lambda := Bowl.InTab.ready.lambda
  far := ⟨_, fun x hx => T.Fill.Entry.holds.mink x (le_trans (by norm_num) hx)⟩
  high _ := bottom buffer.ready

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Tail.Rise.makeIngress

section
open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Cast] [NomNow] [NomNext]
variable [Geo.Widget] [Relay.Press] [Relay.Head] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
variable [E.Size] [G.Office] [T.Glide.Early] [RSky.Lamp]

/-- Year wiring credentials where renewal is nonvacuous. -/
class Picnic : Prop where
  wake [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (hm : lane = .main) : Carrying ∧ Court

end

/-! ## Geometry of probes with respect to the relay -/

open Ultra ZoomCalc Stage Silo Stage.Scenario Nebula Silo.Passport Geo Relay

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- The whole buffer needed for motion, well off the far patches. -/
theorem in_mouth [Forecast.Ready] (hm : lane = .main) {x} (hx : x ∈ basin.zone) :
    hall.level x ≤ hall.d ^ s 630 / 100 := by
  have gap : Calendar.dw * s 630 < (y).dialPrices.a := by
    have hi : Calendar.dw * s 790 < (y).x :=
      Calendar.xw_slot hm (Calendar.run (by decide))
    rw [ay]
    refine lt_of_le_of_lt ?_ <| hi.trans ?_
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr <| (Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
        Calendar.dw_nonneg
    · linarith only [(y).pos]
  have fee : Calendar.Stamp ((y).dialPrices.a) (1e4 * (y).dial.a) := by
    apply Calendar.Tag.of_exact (by ezprice [(y).scale.a]) (by doors [lengths])
  have l : 1e4 * (y).dial.a ≤ hall.d ^ s 630 :=
    (fee.lt (Calendar.stamp_scale.pow _) gap).le
  linarith only [l,bounds hx]

omit [Aperture] [Vista] in
theorem awake_cost :
    wakeFee y toll ≤ trickle / 100 ∧ wakeFee z toll ≤ trickle / 100 := by
  unfold wakeFee
  rw [show toll.cap = (y).year.uCap from rfl]
  constructor <;> price_tail []

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Rise
