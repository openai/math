module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs.Moorings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Armor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.SaltEscort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address.Dial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Wall contributions

Apply the wall staging, gear and contacts to get:

* walks on wall cores and sleeves;
* path routing;
* polar tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs

set_option autoImplicit false

noncomputable section

section

open ZoomCalc Silo Zinc Roads Set
open Room (Pin)

/-! ## Lifting place -/

open Ultra

section
open scoped ZoomCalc.ZRead
variable [Zoom]

theorem cart_read {s : K} {S : Hy ℝ} (h : Reads s S) {x : State K} {X : Hy (State ℝ)}
    (k : Reads x X) : Reads (cart s x) (cart S X) := by
  unfold cart
  zread [h, k]

theorem air {p err δ : K} {w : Copy} {c : Course K} (r : c.Ready p w err δ)
    (s : K) (e : Bool) : Airflow p (c.place s e) where
  lift := by
    obtain ⟨f, g⟩ := r.lifts
    refine ⟨fun z => flip e (cart (rep s) (f z)), ?_⟩
    intro z hz Z k
    exact flip_read _ (cart_read (.rep _) (g hz k))
  hol hz := Address.holAt_place (hol_course r hz) _ _

end

variable [Request] [Design] [Forecast] [Block] [Factory] [Grain]

section
open scoped KArith
variable [Zoom]
variable {b : Brochure} {w : Copy} {z : Param K} {e : Bool} {x : Pin}

/-! ## Scores on the charts -/

theorem Post.bite (q : Post b w e z x) : Cup.bite z :=
  ⟨⟨q.sight.1.1, by karith [q.sight.1.2, tiny.pos]⟩, q.time⟩

section
open scoped KSolve
variable [AddressBook] [PiecerAll]

theorem formula (h : Cup.Hot b w) (m : Cup.mouth z) (pose : Place b w e z x) :
    score b w x = tape (width b) (marker w z) := by
  refine (h.valuation m pose false).trans ?_
  unfold Cup.lo Cup.hi
  rw [h.angle_eq m pose]
  rfl

/-- Awake sleeve gives a chart address, even within our sight cutoff. -/
theorem wake (h : Cup.Hot b w) (i : Locker b) (s : -70 < score b w x) :
    ∃ e z, Post b w e z x := by
  obtain ⟨e, z, m, loc⟩ := h.awake (W := false) s
  refine ⟨e, z, ⟨⟨m.1.1, ?_⟩, m.2⟩, loc⟩
  rw [formula h m.mouth loc] at s
  have thin : 20 * width b ≤ 0.03*p := by
    ksolve (dial := i.dial) [i.thin, i.sand]
  have lo := of_lt_tape i.pos_width le_rfl s
  have hi : marker w z ≤ high p w - z.1 1 :=
    (min_le_left ..).trans (min_le_right ..)
  karith [lo, hi, thin, (tiny.high_bd w).2, tiny.pos]

theorem sailcloth [AxK.Theory] (i : Locker b) (hot : ∀ w, Cup.Hot b w)
    {D : ℝ} (f : Cup.Firing D b) : Canvas Cup.angle b where
  toLocker := i
  hem w x := congrFun ((hot w).apron_eq false) x
  bottom w x := ((hot w).val_mem false x).1
  awake := wake (hot _) i
  angle q := (hot _).angle_eq q.bite.mouth q.place
  formula q := formula (hot _) q.bite.mouth q.place
  probe_hol w l x := by
    cases l
    · exact ⟨_, (hot w).hi_width _⟩
    · exact ⟨_, (hot w).lo_width _⟩
  germ {w e z x l} q t a := by
    have u : |z.2| ≤ 1.136 := t.trans (by karith)
    cases l
    · exact (hot w).hi_germ q.bite q.place u a false
    · exact (hot w).lo_germ q.bite q.place u a false
  soft w _ _ d := (hot w).soft f d false

end

/-! ## Trench readings -/

open scoped Light
open Polder (state)

omit [Block] [Factory] in
theorem water.ratio {y} (a : water b y) :
    Merlin.ratio p (state b.hall y) ≤ 0.8 := by
  rw [Polder.incl]
  exact a.2.trans (by karith)

omit [Block] [Factory] in
theorem water.mid {y} (a : water b y) : |b.hall.R y - 0.116| ≤ 2 * ep :=
  a.1.trans (by karith [tiny.e_pos])

omit [Block] [Factory] in
theorem water.radial {y} (a : water b y) :
    |(state b.hall y).2.2 - 0.116| ≤ 2 * Merlin.ep p := by
  rw [Polder.scale]
  exact a.mid

variable [AddressBook] [Starlight] [Recipe] [Guidebook] [GenericTheory]

section
variable [AxK.Theory] [ArcTheory]

theorem trend (k : Kit b) (sz : z ∈ Course.sheet p) (loc : Place b w e z x) (a : water b x.2) :
    Trend b w e z x := by
  have h := (k.read k.coarse sz loc).alignment a.ratio a.radial
  have angle := h.aperture
  rw [Polder.incl] at angle
  refine ⟨by wks [angle], ?_, ?_, ?_⟩
  · have t := h.time
    rw [Polder.scale] at t
    exact t.trans (by karith [tiny.e_pos])
  · rw [← Polder.scale]
    exact h.radial
  · rw [← (k.gauge sz loc (0, 1)).radial]
    exact lt_of_lt_of_le (by karith) h.speed.1

theorem trench (k : Kit b) (w) (x : Pin) (a : water b x.2) (lo : 0.20 ≤ u x.2) :
    ∃ e z, Post b w e z x := by
  obtain ⟨z, sz, loc⟩ := k.trench x (by wks [lo, a.2]) a.mid w
  have sheet : z ∈ Course.sheet p := ⟨by wks [sz.1], sz.2.trans (by karith)⟩
  have t := trend k sheet loc a
  exact ⟨_, z, ⟨by wks [lo, a.2, t.angle], t.time.trans (by wks [])⟩, loc⟩

end

/-- Compare two wedges at a point of the trench. -/
theorem beats (k : Kit b) {i j y}
    (q : Post b .plus i z x) (r : Post b .minus j y x) (a : water b x.2)
    (bottom : b.hall.R x.2 ≤ 0.116 + 100*p^10) :
    Merlin.gap p .minus y ≤ Merlin.gap p .plus z := by
  have left := k.state_eq q.sheet q.place
  have right := k.state_eq r.sheet r.place
  have waist := ((k.merlin k.coarse).touch (k.fit k.coarse _ i x.1)
    (k.fit k.coarse _ j x.1) q.sheet r.sheet
    (by rw [left, right, sub_self, Cart.size_zero]; exact pow_nonneg tiny.pos.le _)).waist
  rw [left] at waist
  have g := (waist a.ratio a.radial).left
    (show b.hall.R x.2 ≤ _ by wks [bottom])
  exact (le_add_of_nonneg_right (pow_nonneg tiny.pos.le _)).trans g

theorem sounding [PiecerAll] [AxK.Theory] [ArcTheory]
    (k : Kit b) (i : Canvas Cup.angle b) (hot : ∀ w, Cup.Hot b w)
    (slide : ∀ w, Cup.Slide b b w) :
    Sound Cup.angle b where
  toCanvas := i
  axial q := (congrArg (fun v : State K => v.2.1 2) (k.state_eq q.sheet q.place)).trans
    (Polder.z _ _)
  height q := congrArg (fun v : State K => v.2.2) (k.state_eq q.sheet q.place)
  trend q := trend k q.sheet q.place
  trench := trench k
  beats := beats k
  slide q _ small y near := by
    obtain ⟨z, m, loc, d⟩ := (slide _).step q.bite q.place small near.size near.radial
    exact ⟨z, formula (hot _) m loc, Cup.later_coord_le d⟩

end

/-! ## Equipment through the province -/

theorem Post.ended [Zoom] {b w e z x} (q : Post b w e z x) (i : Locker b)
    (late : 1.13 ≤ |z.2|) : Bridge.ended b.hall x.2 :=
  have h := q.site i
  ⟨h.white, h.white.2, h.landing late⟩

omit [Factory] [Grain] in
theorem day [Zoom] [Desk] [Calendar] (e : Ensemble) (d) :
    e.coupon.day d = (e.day d).b := by cases d <;> rfl

variable [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [AddressBook] [Pole.Intake] [Teapot]

theorem cord [Wallet.WallKey] [AlmanacTables] [Zoom] [Desk] [Calendar]
    {P : Province} {j : Stagebill} (hp : P.OK) (hj : j.OK P) : Thread j.b :=
  have well (w : Copy) := Wallet.WallKey.well hp hj w.slot
    (by rw [Teapot.cast.slots]; exact w.slot_mem)
  ⟨fun w => (well w).lifts false, fun t w => (well w).echo t false⟩

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [Credit] [Broker] [Forecast.Ready] [Pack]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {P : Province} (hp : P.OK) {j : Stagebill} {e : Ensemble}
include hp

theorem locker (hj : j.OK P) : Locker j.b := by
  have k := gears hp hj
  exact {
    toReserve := reserve hp hj k.light.ps
    toPacked := Pack.packed hp hj
    arm := k.arm
    air w e v := air ((k.arm w e).ready v) _ _
    thin := ((Teapot.tea hp).firing hj).wide_small
  }

section
variable [Peaks] [Iron] [Scorecard] [Armor] [Jacket]

theorem fleet (he : e.OK P) : Fleet Cup.angle e.coupon where
  toRegister := Jacket.register hp he
  toMusic := Scorecard.music hp he
  picks := Armor.picks _
  cast := Teapot.cast
  lock d := by rw [day]; exact locker hp (he.day d)
  hall d := by rw [day]; exact (he.day d).hall.trans he.y.hall.symm

end

variable [AxK.Theory]

theorem canvas (hj : j.OK P) : Canvas Cup.angle j.b :=
  sailcloth (locker hp hj) ((Teapot.tea hp).hot hj) ((Teapot.tea hp).firing hj)

theorem panels (he : e.OK P) (d) : Canvas Cup.angle (e.coupon.day d) := by
  rw [day]; exact canvas hp (he.day d)

variable [ArcTheory] [GenericTheory] [Starlight] [Recipe] [Guidebook]

theorem sound (hj : j.OK P) : Sound Cup.angle j.b :=
  sounding (gears hp hj) (canvas hp hj) ((Teapot.tea hp).hot hj) ((Teapot.tea hp).slide hj hj)

end

/-! ## Contracts -/

public theorem pier [AxK.Theory] [ArcTheory] [GenericTheory] [Starlight] [Recipe] [Guidebook]
    [Wallet.WallKey] [Pole.Survey] [Room.Polaris.Book] : Wallet.WallPier where
  hall hp hj birth := (sound hp hj).hall Teapot.cast (cord hp hj) birth.age

variable [Peaks] [Iron] [Scorecard] [Armor] [Jacket]

public theorem funds [ArcTheory] [GenericAPI.SizeTheory] : WallFunds where
  funds hp he := (fleet hp he).funds

variable [AxK.Theory]

public theorem port : Gulf.WallPort where
  docks hp he d := by
    have f := fleet hp he
    refine f.port d (panels hp he d) ?_
    intro pair
    cases d
    · exact f.first.fee
    · exact paired_fee hp he pair

variable [ArcTheory]

public theorem silver [Loom] [Facia] [Bank] [Lock] : WallSilver where
  refines hp he hf g := Pairing.test (f := Cup.angle) {
    fleet := fleet hp he
    glaze := (Bank.gold hp he).silverGlaze (Lock.frame hp he.y) g
    left := panels hp he
    right := panels hp hf
    compare d w := by
      rw [day, day]
      exact (Teapot.tea hp).lease.compare (he.day d) (hf.day d) w _ _
    silver := g
  }

variable [GenericTheory] [IntegrationTheory] [Starlight] [Recipe] [Guidebook]

public theorem hail [ElemTheory] : Wallet.WallHail where
  hail hp he := by
    apply (fleet hp he).hail
    · intro d; rw [day]; exact sound hp (he.day d)
    · intro d; rw [day]; exact Armor.dial hp (he.day d)
    · intro w q due size level
      exact (Jacket.wins hp he due size level).1

public theorem paths [Loom] [Bank] [Wallet.WallKey] [Bridge.Escort] : Jetty.WallPaid where
  paid hp hj := by
    have r := fleet hp hj.solo
    have h := Bridge.Escort.get hp hj
    refine r.unloads (sound hp hj) (cord hp hj) (Bank.gold hp hj.solo) ?_ ?_
    · exact fun age dw v => ⟨rfl, fun q t => h.dawn age dw v (q.ended r.first t)⟩
    · exact fun v a δ ha hδ => ⟨rfl, fun q t => h.renewal v a δ ha hδ (q.ended r.first t)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Wall.Springs.pier
  SmoothBranching.ADS.Ext.Relay.Wall.Springs.funds
  SmoothBranching.ADS.Ext.Relay.Wall.Springs.port
  SmoothBranching.ADS.Ext.Relay.Wall.Springs.silver
  SmoothBranching.ADS.Ext.Relay.Wall.Springs.hail
  SmoothBranching.ADS.Ext.Relay.Wall.Springs.paths

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs
