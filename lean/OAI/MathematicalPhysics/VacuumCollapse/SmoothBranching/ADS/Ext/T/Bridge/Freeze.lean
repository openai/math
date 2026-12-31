module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Hem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Join
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Fuse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Stair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# The main bridge; freeze

ADS `tglide`. After the determinant adjustment, this is the second
and last campaign of feedback on the torus pile. We use a different
feature set from the private campaign: no detuning, no protected
wave cores; instead, disks whose sources can be invisibly adjusted
for conservation.

We can now take out the elliptic inputs for:

* private activity (in fact frozen already)
* main activity
* main quiet

Here we collect these and conclude the analysis of feedback.
The downstream metric is defined by real representatives; later we'll
operationalize these elliptic inputs to obtain it exactly.

* `Heart`: the actual deck and run
* `Freeze` and its specs `Solid`, `Trigger` (after both campaigns).
  In particular `Trigger` allows authenticating both deck calculations
  at the very metrics we eventually use. To describe that agreement,
  see `Manifest`/`Signature`.
* `Cross`: proof of `Solid` and `Trigger` — the main solution is still
  a *very* high-accuracy match to the quiet rings solution, letting us
  use it as disk forecast.
* `Wick`: sealing to real conservation, still with shadow support
  constrained tightly enough, and simultaneously realizing all solutions.
* `Breakfast`: resulting raw solutions for the frozen system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section

open ZoomCalc Ell J.Anchor Glide Stage

open Ultra

namespace Heart

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [KRespond]
variable [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] [MainBase] [Det.Join] [BareMain]
variable [Bell]

def deck : Deck Unit where
  b := budget .main
  tax := 0
  lam := lambda .base
  rack _ := rack .main BareMain.naked
  pit := Hidden.D
  fort := ∅
  sd := Det.Join.Sd
  veil := 0
  core _ := 0
  frame _ _ := 1

variable {X : Shot} {w : ℝ}

lemma total (X) : deck.total X = X.S + X.D := zero_add _
lemma gauge (X) : deck.gauge X = X.H := zero_add _

lemma width : deck.endWidth ≤ s 579.53 := by
  change endpoint .main ≤ _
  unfold endpoint; bridge_budget []

lemma fee : deck.b.fee = s 579.2 := rfl

lemma wide : deck.b.fee ≤ deck.endWidth := by
  rw [fee]; change _ ≤ endpoint .main
  unfold endpoint; bridge_budget []

lemma valid : deck.Valid deck.b.fee deck.start :=
  ⟨⟨le_rfl, wide⟩, .zero, Deck.widen_m Det.Join.gem.light.sourceS (by rw [fee]; price []),
    .zero, .inl rfl, empty_support _, Det.Join.gem.disk_s, empty_support _, .zero,
    show Price _ (deck.sd-deck.sd) by rw [sub_self]; exact .zero, .zero⟩

lemma total_base : deck.total deck.start = Det.Join.Sd := by rw [total]; exact zero_add _

lemma navigable : deck.Navigable := deck.navigable (fun _ => ⟨_, _, BareMain.good, rfl⟩)

class Ledger [Oracle] where
  quiet : Shot
  active : Shot
  reached : deck.Bridged quiet active

class Clear : Prop where
  zero : Hidden.H = 0

section
omit [MainBase] [Det.Join] [BareMain]
theorem clear [Oracle] [Radii.Spec] [RawFamily] [Rings.Ledger] [Rings.Checkpoint] : Clear :=
  ⟨Rings.Checkpoint.zero⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Heart.clear
end

lemma ice_eq [Clear] : deck.field deck.start = ice Det.Join.Sd Hidden.H := by
  change kcr _ _ _ (deck.total deck.start) _ = _
  rw [total_base, gauge, Clear.zero]
  rfl

lemma cart [Clear] : BareMain.naked.ann.gCart = deck.field deck.start := by
  rw [BareMain.ann, ice_eq, ← Det.Join.g]
  exact Tuned.gCart MainBase.adjusted

lemma view [Screw.Theory] (X i) : deck.view X i = deck.field X :=
  Screw.Theory.zoom.pull_one _

lemma done [Clear] [Cal.ZoomTheory] : deck.Done deck.b.fee deck.start :=
  ⟨valid, div_zero _, by rw [ice_eq]; exact Det.Join.gem.conserved⟩

variable [GenericTheory] [Belt.Geometry] [Loop.Layout]

lemma pit_sep (i) : Disjoint (deck.berth i) (hull deck.pit) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨j, k⟩ := Hidden.pit.outer hy
  have a := tube_area BareMain.good (room_tube BareMain.good hx)
  exact (halo_deep (BareDisk.good j) ((mon_pos _).le.trans k)).not_main_box map_base
    (find_area (map_base.reg _) a)

variable [Clear] [Screw.Theory] [Cal.ZoomTheory] [AxK.Theory] [Forecast.Ready]

lemma qualified : deck.Qualified where
  budget := budget_good _
  tax := le_rfl
  cheap := mul_nonneg (by norm_num) deck.b.E_pos.le
  lam := lam_price .main
  par _ := rfl
  valid _ := rack_valid _ BareMain.good
  fee _ := rack_fee _ _
  zero _ := rfl
  ann _ := room_ann BareMain.good
  tube _ := room_tube BareMain.good
  pitch_sep h := (h (Subsingleton.elim ..)).elim
  pit_sep := pit_sep
  fort_sep _ := Set.disjoint_empty _
  wall := Set.empty_subset _
  start := done
  terminal := Hidden.pit.terminal
  initial := Det.Join.gem.ky.mono (show 0.42*hVal+0 ≤ _ by price [])
  veil := .zero
  hidden := empty_support _
  gauge := .zero
  aligned i := by rw [view, ← cart]; exact fun _ _ => rfl
  mild _ := ⟨ExactPrice.one, .zero⟩
  source _ := .zero
  inside _ := empty_support _
  size _ := .zero
  recovers _ := fun _ _ => congrFun (div_zero _) _
  lip _ _ _ _ _ _ :=
    ⟨show KY _ _ ((0 : KFieldM)-0) by rw [sub_self]; exact .zero, fun _ => .refl _⟩
  edit _ _ _ := ⟨rfl, rfl⟩

variable [ArcTheory] [BoxTheory]

omit [GenericTheory] [Belt.Geometry] [Loop.Layout] [Screw.Theory] [Cal.ZoomTheory] in
lemma china_base : China deck.b.fee (deck.total deck.start) (deck.gauge deck.start) := by
  have c : China (s 477) Det.Join.Sd Hidden.H :=
    (second_china.widen (by price [])).advance Det.Join.gem.light.sourceS Det.Join.gem.light.sourceH
      (Det.Join.price.mono (by price [])) (by rw [sub_self]; exact .zero)
  rw [total_base, gauge]
  rw [Clear.zero] at c
  exact c.widen (by rw [fee]; price [])

lemma china_pair (x : deck.Valid w X) :
    China w X.D 0 ∧ China w (deck.total X) X.H := by
  have b : 3*w ≤ 1.77*deck.E := by karith [qualified.width_tiny x.width, deck.b.E_pos]
  have c := china_base.widen x.width.1
  rw [total_base, gauge] at c
  have d := c.advance x.pit .zero (x.pit_price.mono b)
    (show Price _ ((0 : KFieldV)-0) by rw [sub_self]; exact .zero)
  refine ⟨d, d.advance (qualified.total_src x) x.gauge ?_ ?_⟩
  · rw [total, add_sub_cancel_right]
    exact x.seam_price.mono b
  · rw [sub_zero]
    exact x.gauge_price.mono b

variable [Respond] [Threshold] [SealTheory] [TransferTheory]
  [IntegrationTheory] [Canals.Theory] [Kerr.BLTheory]
  [Oracle] [Deck.Engine]

/-- Success of the main campaign. -/
@[instance_reducible] def pack : Ledger :=
  have s := stocked deck china_base
  have h := Deck.Engine.run qualified (qualified.routes navigable s)
  ⟨_, _, h.choose_spec.choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Heart.pack

end Heart

/-! ## Wrapping up both bridges

Freeze the main shots and disk solution. The next question will be
realization. We hand over

* main shots and geometric support facts, giving us room to maneuver
  for real realizations
* wave data
* the accuracy of the solutions after leaving the decks
* the two-tier expense account
* conditional anchor credit, to be called after assembly of venues.
-/

section

variable [Request] [Design] [Forecast] [Block]

structure Plate where
  S : KFieldM
  H : KFieldV
  lam : K

def Shot.plate (X : Shot) : Plate := ⟨X.S + X.D, X.H, X.lam⟩

/-- Quiet = false; seam goes on positive side.
Active = true; seam goes on negative side. -/
def platingCosmo (active : Bool) : K := if active then 0 else lambda .base

def wasted (active : Bool) (p : K) := if active then -p else p

/-- Bridge width ceiling on main. -/
abbrev wageM : ℝ := s 579.75

variable [Ridge] [Loop] [Fleet]

abbrev tickPhase (l) := phase (Fleet.naked l)

def Water (x) := ∃ l, Halo (Belt.base l) x

def Band (w : ℝ) (x) := |tickPhase .main x| ≤ mon w

def Cleared (active : Bool) (w : ℝ) (x) := mon w ≤ wasted active (tickPhase .main x)

def Islands (w : ℝ) (x) := ∃ i, mon w ≤ tickPhase (.disk i) x

variable [KRespond]

def Plate.metric (p : Plate) : KFieldM := kcr hZ Atlas.spin p.lam p.S p.H

structure Works (w : ℝ) (p : Plate) : Prop where
  tiny : Price (0.9*hVal) p.lam
  china : China w p.S p.H
  light : Light w hZ Atlas.spin p.lam p.S p.H

structure FromWater (p : Plate) : Prop where
  S : ∀ x, p.S x ≠ 0 → Water x
  H : ∀ x, p.H x ≠ 0 → Water x

structure Reflection (active : Bool) (X : Shot) : Prop where
  works : Works wageM X.plate
  conserve : EE.Spot.divDen X.plate.metric X.plate.S = 0
  cosmo : X.lam = platingCosmo active
  seam : KSourceM wageM X.S
  small : Price Lane.main.startWt X.S
  disk : China wageM X.D 0
  source : ∀ x, X.S x ≠ 0 → Band (s 579.15) x ∧ Cleared active (s 579.55) x
  gauge : ∀ x, X.H x ≠ 0 → Band (s 579.15) x
  pit : ∀ x, X.D x ≠ 0 → Islands (s 472) x

variable [Radii.Spec] [RawFamily]

def Fire.plate (a : Fire) : Plate := ⟨a.x.core + a.S, a.H, 0⟩

/-- The frozen elliptic solutions. -/
class Freeze where
  main : Bool → Shot
  fire : Fire

/-- High-derivative accuracy through two feathers. -/
def Pair (f g : KFieldM) : Prop :=
  ∃ u v, Feather (s 478) (s 569) u ∧ Feather (s 579.75) (s 799) v ∧
    g = f + u + v

variable [Freeze]

abbrev latePlate (active) := (Freeze.main active).plate
abbrev bare := Round.naked Freeze.fire.θ

def Account (l : Lane) (g : KFieldM) :=
  Close kBelt (charge l 1.722) g (Fleet.naked l).ann.gCart

class Solid : Prop where
  lit : Freeze.fire.Lit
  tuned : Freeze.fire.θ ∈ knobs
  disk : Works (s 473) Freeze.fire.plate
  waves : FromWater Freeze.fire.plate
  main (b) : Reflection b (Freeze.main b)
  stock : Pair bare Freeze.fire.plate.metric
  expense (b) : Pair bare (latePlate b).metric
  hearth (j) : Account (.disk j) (Freeze.fire.hearth j)
  direct (b) : Account .main (latePlate b).metric
  forecast (j b) : Account (.disk j) ((Freeze.fire.twist j).pull (latePlate b).metric)

open Silo Fill

/-- Belt of exact realization for the fully assembled metrics. -/
def stretch : Set (KV 4) := {x | |AxK.srad x - 3| ≤ 0.45}

structure Manifest [Vista] [Table] : Prop where
  lock (j) : Gear.screw j = Freeze.fire.twist j
  central : Set.EqOn (sector none) (latePlate false).metric stretch
  main : Set.EqOn (venue .main) (latePlate true).metric stretch
  disk (j) : Set.EqOn (venue (.disk j)) (Freeze.fire.hearth j + Freeze.fire.spark j) stretch

variable [Bell] [Oracle]

class Trigger : Prop where
  launch [Vista] [Table] : Manifest → ∀ l, Credit l (Fleet.naked l) (mood l) (venue l)
  gear [Vista] [Table] : Manifest → ∃ inst : Gear, @Gear.fire _ _ _ _ _ _ _ _ _ _ _ _ inst = Freeze.fire

end

section
variable [Zoom] {w W : ℝ}

lemma lighter {h a l S H} (p : Light w h a l S H) (e : w ≤ W) : Light W h a l S H :=
  { p with width := p.width.mono e
           sourceS := Deck.widen_m p.sourceS e
           sourceH := Deck.widen_v p.sourceH e }

end

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

section
variable [Belt.Geometry]

omit [Belt.Geometry] in
lemma halo_site {l n x} (g : Naked.Good l n) (p : x ∈ site l n) :
    x ∈ (Belt.base l).area :=
  tube_area g (room_tube g (High.mono p (by cases l <;> unfold endpoint <;> bridge_budget [])))

omit [Forecast] in
lemma Halo.stretch {l x} (h : Halo (Belt.base l) x) : x ∈ stretch :=
  (h.close (map_base.reg _)).1.trans (by karith)

end

omit [Forecast] [Ridge] [Loop] in
lemma stretch_map [Screw.Theory] (c : Screw K) : Set.MapsTo c.map stretch stretch := by
  intro x h
  change |AxK.srad _ - 3| ≤ _
  rwa [Screw.Theory.zoom.radius]

omit [Forecast] [Ridge] [Loop] in
lemma stretch_belt : stretch ⊆ kBelt := by
  intro x h
  have ⟨l, u⟩ := abs_le.mp h
  exact Or.inl ⟨by karith [l], by karith [u]⟩

omit [Forecast] [Ridge] [Loop] in
lemma mer_stretch : Mer.tube ⊆ stretch := fun _ h =>
  let p : Shadows (1/4:K) (1/4) := Shadows.one.div (.ofNat 4) (by norm_num)
  ((h.1.sub (.ofNat 3)).abs.lt p (by norm_num)).le.trans (by karith)

section

variable {l : Lane} {n : Naked}

lemma span_stretch [Belt.Geometry] (g : Naked.Good l n) : site l n ⊆ stretch :=
  fun _ h => (halo_area (map_base.reg _) (halo_site g h)).stretch

end

section
variable [Radii.Spec] [RawFamily] [KRespond]
variable [Ridge.Valid] [Screw.Theory] [Atlas.Geometry]
variable [GenericTheory] [Loop.Layout] [Belt.Geometry]
variable {a : Fire} {j : Center} {x : KV 4}

omit [Forecast] in
lemma Fire.Lit.live (g : a.Lit) (h : a.spark j x ≠ 0) : Home j x :=
  let ⟨m, p⟩ := g.spark_support j h
  home_pin _ m p.price

omit [Forecast] in
lemma Fire.Lit.zero (g : a.Lit) (h : x ∈ (diskB j).area) : a.spark j x = 0 :=
  of_not_not fun k => (g.live k).not_area _ h

end

variable [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Bell] [Oracle]

namespace Heart
variable [Hidden] [MainBase] [Det.Join] [BareMain]

omit [Oracle] in
lemma field (X : Shot) : X.plate.metric = deck.field X := by
  change _ = kcr _ _ _ (deck.total X) _
  rw [total, gauge]; rfl

omit [Oracle] in
lemma far : deck.endWidth ≤ wageM :=
  width.trans (by unfold wageM; price [])

variable [Ledger]

def choice (active : Bool) := if active then Ledger.active else Ledger.quiet

lemma bridge (b) : deck.Done deck.endWidth (choice b) := by
  cases b
  · exact Ledger.reached.neg
  · exact Ledger.reached.pos

variable [Fleet] [Fleet.True]

omit [Oracle] [Ledger] in
lemma band {x} (h : x ∈ deck.neck) : Band (s 579.15) x := by
  obtain ⟨_, h⟩ := h
  unfold Band tickPhase
  rw [Fleet.True.main]
  have a : High (s 579.15) (phase BareMain.naked x) :=
    ((Price.of_mon h).high (by rw [fee];price [])).sub_trans
      (BareMain.good.pJ_price.high (by bridge_budget []))
  exact a.abs_lt_mon.le

lemma gap (b) {x} (h : (choice b).S x ≠ 0) :
    Cleared b (s 579.55) x := by
  have low : mon deck.endWidth ≤ wasted b (deck.pitch () x) := by
    cases b
    · obtain ⟨⟨⟩, -, a, k⟩ := Ledger.reached.pos_support h
      rwa [abs_of_nonneg k] at a
    · obtain ⟨⟨⟩, -, a, k⟩ := Ledger.reached.neg_support h
      rwa [abs_of_nonpos k] at a
  have p : Price (s 579.55) (BareMain.naked.spot.pJ-BareMain.naked.spine.p₀) :=
    BareMain.good.pJ_price.mono (by bridge_budget [])
  obtain v := abs_lt.mp (((Price.mon _).add p.abs).high
    (lt_of_le_of_lt width (by price []))).abs_lt_mon
  obtain ⟨lo, hi⟩ := abs_le.mp (le_refl |BareMain.naked.spot.pJ-BareMain.naked.spine.p₀|)
  change _ ≤ wasted b (BareMain.naked.spine.pitch x - BareMain.naked.spot.pJ) at low
  unfold Cleared tickPhase
  rw [Fleet.True.main]
  cases b <;> simp only [phase, wasted, Bool.false_eq_true, ↓reduceIte] at low ⊢ <;>
    karith [lo, hi, low, v.2]

omit [Oracle] [Ledger] in
lemma pit {x} (h : x ∈ hull deck.pit) : Islands (s 472) x := by
  obtain ⟨j, k⟩ := Hidden.pit.outer h
  refine ⟨j, ?_⟩
  rwa [tickPhase, Fleet.True.disk, ← disk_depth (BareDisk.good j)]

variable [GenericTheory] [Belt.Geometry] [Loop.Layout]
variable [Clear] [Screw.Theory] [Cal.ZoomTheory] [AxK.Theory] [Forecast.Ready]
variable [ArcTheory]

lemma reflection [BoxTheory] (b) : Reflection b (choice b) :=
  let x := bridge b
  let c := china_pair x.toValid
  { works := by
      have p := c.2
      have h := qualified.light x.toValid
      rw [gauge] at h
      rw [total] at p h
      exact ⟨(qualified.lam_price x.lam).mono
        (show _ ≤ (budget .main).top by bridge_budget []), p.widen far, lighter h far⟩
    conserve := by
      rw [field, Shot.plate]
      dsimp
      rw [← total]
      exact Deck.global_div (qualified.total_src x.toValid) (qualified.conserves x)
    cosmo := by cases b; exact Ledger.reached.lam; exact Ledger.reached.zero
    seam := Deck.widen_m x.seam far
    small := x.seam_price.mono (show _ ≤ 1.77*(budget .main).E by bridge_budget [])
    disk := c.1.widen far
    source := fun _ h => ⟨band (x.seam_sub h), gap _ h⟩
    gauge := fun _ h => band (x.gauge_sub h)
    pit := fun _ h => pit (x.pit_sub h) }

variable [LightTheory]

lemma direct (b) : Account .main (choice b).plate.metric := by
  rw [Account, Fleet.True.main, cart, budget_charge, field]
  exact (qualified.start_close (bridge b).toValid).2.metric

variable [Respond] [Heat] [BoxTheory]

omit [Fleet] [Fleet.True] in
lemma feather (b) : Feather wageM (s 799) ((choice b).plate.metric - deck.field deck.start) := by
  rw [field]
  exact ⟨fun x h => ((qualified.fuel (bridge b)).hol x h |>.mono (disc_anti far)).sub
      (((qualified.fuel qualified.start).hol x h).mono (disc_anti (wide.trans far))),
    fun _ h => ((qualified.start_close (bridge b).toValid).2.metric _ h).mono
      (show _ ≤ 1.722*(budget .main).E by bridge_budget [])⟩

lemma credit {q p}
    (night : Set.EqOn q (choice false).plate.metric stretch)
    (day : Set.EqOn p (choice true).plate.metric stretch) :
    Credit .main (Fleet.naked .main) q p := by
  rw [Fleet.True.main]
  refine qualified.credit Ledger.reached (qualified.fuel Ledger.reached.pos).toServiced () rfl rfl ?_ ?_
  · intro x h
    rw [view, night (span_stretch BareMain.good h), field]
    change Price _ (_ - deck.field Ledger.quiet x)
    rw [sub_self]; exact .zero
  · rw [view]
    rw [field] at day
    exact day.symm.mono (span_stretch BareMain.good)

end Heart

variable [Radii.Spec] [RawFamily] [Rings.Ledger]

namespace Rings

omit [Oracle] [Ledger] in
lemma start_view [Round.Lock] (j) :
    (BareDisk.naked j).ann.gCart = deck.view deck.start j := by
  rw [BareDisk.gCart, Round.Lock.disk, Deck.view, start_field]
  rfl

lemma total_fire : fire.plate.S = deck.total Ledger.active :=
  (total hot.toValid).symm

lemma burning : fire.plate.metric = deck.field Ledger.active :=
  (field hot.toValid).symm

variable [Forecast.Ready] [AxK.Theory] [Cal.ZoomTheory]
variable [Ridge.Valid] [Round.Lock] [Yard] [RawVac.Theory]

lemma water [GenericTheory] [Loop.Layout] [Belt.Geometry] : FromWater fire.plate := by
  have w : ∀ x ∈ deck.neck, Water x := by
    intro x h
    obtain ⟨i, k⟩ := qualified.neck_berth h
    have g := BareDisk.good i
    exact ⟨_, halo_area (disk_reg _) (tube_area g (room_tube g k))⟩
  refine ⟨?_, fun x hx => w _ (hot.gauge_sub hx)⟩
  intro x hx
  rcases (Function.support_add ..) (show x ∈ Function.support (fire.x.core+fire.S) from hx) with a|b
  · obtain ⟨_, h⟩ := home_wall (Or.inr (lit.quality.support a))
    exact ⟨_, h.toHalo⟩
  · exact w _ (hot.seam_sub b)

variable [ArcTheory] [BoxTheory]

lemma works : Works (s 473) fire.plate := by
  have c := china hot.toValid
  rw [gauge, ← total_fire] at c
  exact ⟨.zero, c.widen end_room, lit.quality.light⟩

variable [LightTheory] [Respond] [Heat] [Screw.Theory]

omit [Oracle] [Ledger] [Screw.Theory] in
lemma service {w X} (x : deck.Done w X) : deck.Serviced w X :=
  (qualified.fuel x).toServiced

omit [Oracle] [Ledger] in
lemma money {w X} (x : deck.Done w X) (j) :
    Close kBelt (charge (.disk j) 1.722) (deck.view X j) (BareDisk.naked j).ann.gCart := by
  rw [start_view, budget_charge]
  exact (qualified.start_close x.toValid).2.view (service x) (service qualified.start) j

omit [Oracle] [Ledger] [Screw.Theory] in
lemma feather {X} (x : deck.Done deck.endWidth X) :
    Feather (s 478) (s 569) (deck.field X - Round.naked Tuned.θ) := by
  have c := (service x).toLocal.sub ((service qualified.start).toLocal.weaken finish.1 .rfl)
  rw [← start_field]
  exact ⟨(c.weaken (end_room.trans (by price [])) .rfl).hol, fun _ h =>
    ((qualified.start_close x.toValid).2.metric _ h).mono
      (show _ ≤ 1.722*(budget (.disk 0)).E by bridge_budget [])⟩

lemma foresee {j : Center} {g}
    (future : Close kBelt (tune (.disk j)) g (deck.field Ledger.quiet)) :
    Close kBelt (tune (.disk j)) ((fire.twist j).pull g) (deck.view Ledger.quiet j) := by
  have q := service Ledger.reached.neg
  have m : (fire.twist j).Mild := (service hot).frame j
  have u : Screw.Close (tune (.disk j)) (fire.twist j) (deck.frame Ledger.quiet j) :=
    (Ledger.reached.frame j).symm.mono (tune_top _)
  intro x h
  have a := Deck.pull_price m h (f := g - deck.field Ledger.quiet)
    (future _ (Deck.round_belt.map _ h))
  rw [Screw.pull_sub, Pi.sub_apply] at a
  have b := q.toLocal.change Deck.round_belt m (q.frame j) u h (q.size _ h)
  rw [add_zero] at b
  exact a.sub_trans b

variable [Atlas.Geometry] [GenericTheory] [Loop.Layout] [Belt.Geometry]

lemma credit {j} {g q p}
    (future : Close kBelt (tune (.disk j)) g (deck.field Ledger.quiet))
    (night : Set.EqOn q ((fire.twist j).pull g) stretch)
    (day : Set.EqOn p (fire.hearth j + fire.spark j) stretch) :
    Credit (.disk j) (BareDisk.naked j) q p := by
  have n := BareDisk.good j
  refine qualified.credit Ledger.reached (service hot) j rfl rfl ?_ ?_
  · intro x h
    have s := span_stretch n h
    rw [night s]
    exact (foresee future _ (stretch_belt s)).sub_symm
  · intro x h
    rw [day (span_stretch n h), Pi.add_apply, lit.zero (halo_site n h), add_zero, hearth]

end Rings

/-! ### The crossing

Coming from the **last quiet** rings shot, the determinant jump,
then also the whole main feedback, count as higher-than-target
disturbances at rings prices. The mood used by the disk
anchor can actually be the completed main solution (on either side).
-/

namespace Cross

variable [Hidden] [MainBase] [Det.Join] [BareMain]

@[instance_reducible] def freeze [Heart.Ledger] : Freeze :=
  ⟨Heart.choice, Rings.fire⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Cross.freeze

variable [Heart.Clear] [Rings.Checkpoint] [AxK.Theory] [LightTheory]

lemma jump :
    Feather (s 478) (s 573)
      (Heart.deck.field Heart.deck.start - Rings.deck.field Rings.Ledger.quiet) := by
  have e : Rings.deck.field Rings.Ledger.quiet = ice Hidden.Sd1 Hidden.H := by
    rw [Rings.Checkpoint.sd1, Heart.Clear.zero]
    exact Rings.ice_eq Rings.Ledger.reached.neg.toValid Rings.Ledger.reached.empty
  rw [Heart.ice_eq, e]
  have a := lighter Det.Join.gem.light (show (s 477 : ℝ) ≤ s 478 by price [])
  have b := lighter Hidden.gem1.light (show (s 473 : ℝ) ≤ s 478 by price [])
  have y := LightTheory.lip a b (by rw [sub_self]; exact .zero)
    (price_y Det.Join.price) (by rw [sub_self];exact .zero)
  exact ⟨fun _ h => ((LightTheory.sol a).hol _ h).sub ((LightTheory.sol b).hol _ h), y.bound⟩

variable [Heart.Ledger] [Forecast.Ready] [Cal.ZoomTheory] [GenericTheory] [Belt.Geometry] [Loop.Layout]
variable [ArcTheory] [BoxTheory] [Respond] [Heat] [Screw.Theory]

attribute [local instance] freeze

lemma future (b j) : Close kBelt (tune (.disk j)) (latePlate b).metric (Rings.deck.field Rings.Ledger.quiet) := by
  intro x h
  have a := (Heart.feather b).price _ h
  have u : tune (.disk j) ≤ s 573 := (tune_top _).trans (by bridge_budget [])
  exact Price.sub_trans (a.mono (u.trans (by price []))) ((jump.price _ h).mono u)

variable [Ridge.Valid] [Round.Lock] [Rings.Yard] [RawVac.Theory]

lemma expense (b) : Pair bare (latePlate b).metric := by
  let M := Heart.deck.field Heart.deck.start
  refine ⟨M - bare, _, ?_, Heart.feather b, ?_⟩
  · rw [← sub_add_sub_cancel M (Rings.deck.field Rings.Ledger.quiet)]
    have f := Rings.feather Rings.Ledger.reached.neg
    exact ⟨fun _ h => (jump.width _ h).add (f.width _ h),
      fun _ h => ((jump.price _ h).mono (by price [])).add (f.price _ h)⟩
  · rw [add_sub_cancel, add_sub_cancel]; rfl

variable [Fleet] [Fleet.True]

theorem solid : Solid where
  lit := Rings.lit
  tuned := Tuned.tuned
  disk := Rings.works
  waves := Rings.water
  main := Heart.reflection
  stock := by
    change Pair _ Rings.fire.plate.metric
    rw [Rings.burning]
    refine ⟨_, 0, Rings.feather Rings.hot, ⟨fun _ _ => Hol.const _, fun _ _ => Price.zero⟩, ?_⟩
    change _ = _ + (_ - bare) + _
    rw [add_sub_cancel, add_zero]
  expense := expense
  hearth j := by
    change Account _ (Rings.fire.hearth _)
    rw [Account, Fleet.True.disk, Rings.hearth]
    exact Rings.money Rings.hot j
  direct := Heart.direct

  forecast j b := by
    rw [Account, Fleet.True.disk]
    have l : charge (.disk j) 1.722 ≤ tune (.disk j) := by
      rw [budget_charge]
      exact le_trans (by karith [(budget (.disk j)).E_pos]) (tune_energy _)
    exact fun _ h => ((Rings.foresee (future b j) _ h).mono l).sub_trans
      (Rings.money Rings.Ledger.reached.neg j _ h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Cross.solid

open Silo Fill
variable [Atlas.Geometry] [Mer.PatchTheory]

theorem trigger : Trigger where
  gear h :=
    ⟨Rings.gear Fleet.True.disk ⟨h.lock, fun j => (h.disk j).mono mer_stretch⟩, rfl⟩
  launch h l := by
    cases l with
    | main => exact Heart.credit h.central h.main
    | disk j =>
      rw [Fleet.True.disk]
      let b := decide (j ≠ 1)
      refine Rings.credit (future b j) ?_ (h.disk j)
      intro x hx
      change (Gear.screw j).pull _ _ = (Freeze.fire.twist j).pull _ _
      rw [h.lock, Screw.pull, Screw.pull]
      congr 2
      have k := stretch_map (Freeze.fire.twist j) hx
      by_cases c : j = 1
      · rw [ite_eq_left c, show b = false from decide_eq_false (not_not.mpr c)]
        exact h.central k
      · rw [ite_eq_right c, show b = true from decide_eq_true c]
        exact h.main k

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Cross.trigger

end Cross
end

/-! ## Triggering from full metrics -/

section
open ZoomCalc Ell J.Anchor Glide Stage Fill Silo

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet]

section

variable {l : Lane} {x : KV 4}

lemma tick_mul (l x) : tick l x * mon (sleeve l) = tickPhase l x :=
  by rw [← quiet_eq, tick, div_mul_cancel₀]
     rw [quiet_eq];exact (mon_pos _).ne'

lemma tick_area (h : Price 0 (tick l x)) : x ∈ (Belt.base l).area := by
  have g := Fleet.good l
  apply tube_area g (high_tube g.regular.toSizes _)
  change High 0 (tickPhase _ _)
  rw [← tick_mul]
  exact (h.mul (Price.mon _)).high (by simpa using sleeve_pos l)

end

variable [KRespond] [Radii.Spec] [RawFamily] [Freeze]

section
variable [Solid] [Ridge.Valid]

lemma clock_shadow (j) :
    Shadows (Freeze.fire.twist j).a 1 ∧ Shadows (Freeze.fire.twist j).b 0 :=
  Round.cog_sh j (Solid.lit.quality.detune j)

lemma clock_mild (j) : (Freeze.fire.twist j).Mild :=
  Round.cog_mild j (Solid.lit.quality.detune j)

lemma clock_close (j) : Screw.Close (2*hVal) (Freeze.fire.twist j) 1 :=
  Round.cog_close j (Solid.lit.quality.detune j)

end

variable [Vista] [Table] [Flask]

class Signature : Prop extends Manifest where
  rest (j) : Set.EqOn (readCloth (bed (.disk j))) (Freeze.fire.hearth j) stretch

variable [Signature]

section

variable [Bell] [Oracle] [Trigger]

theorem ready [Forecast.Ready] [Laws] : Prepared :=
  prepared_of_credit (Trigger.launch Signature.toManifest)

@[instance_reducible] def launch : Gear := (Trigger.gear Signature.toManifest).choose

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.ready SmoothBranching.ADS.Ext.T.Bridge.launch

end

namespace Bales

variable [Solid]

section
variable [Ridge.Valid] [Screw.Theory] [Atlas.Geometry]

omit [Atlas.Geometry] in
private lemma atDisk (j) :
    Set.EqOn (sector (some (.disk j))) (Freeze.fire.plate.metric + Freeze.fire.hard j) stretch := by
  rw [sector, Signature.toManifest.lock]
  let c := Freeze.fire.twist j
  intro x h
  have p : c.unwind.pull (Freeze.fire.hearth j) = Freeze.fire.plate.metric :=
    Screw.Theory.zoom.unwind_pull (clock_mild j).ne_zero _
  rw [Pi.add_apply, ← p]
  change _ = c.unwind.pull _ x + c.unwind.pull _ x
  rw [Screw.pull, Signature.toManifest.disk j (stretch_map _ h), Pi.add_apply, mul_add, add_mul]
  rfl

omit [Atlas.Geometry] in
lemma packed (l : Fill.Sector) :
    ∃ g, Pair bare g ∧ Set.EqOn (sector l) (g + optional Freeze.fire.hard l) stretch := by
  have t := Signature.toManifest
  cases l with
  | none => exact ⟨_, Solid.expense false, by rw [optional, add_zero]; exact t.central; simp⟩
  | some l => cases l with
    | main => exact ⟨_, Solid.expense true, by rw [optional, add_zero]; exact t.main; simp⟩
    | disk j => exact ⟨_, Solid.stock, atDisk j⟩

@[instance_reducible] def cargoOf [Gear] (e : Gear.fire = Freeze.fire) : Cargo where
  hard := Freeze.fire.hard
  raw j := by rw [e]; exact Solid.lit.cargo j
  tuned := by rw [e]; exact Solid.tuned
  expand l := by
    rw [e]
    obtain ⟨_, ⟨u, v, a, b, rfl⟩, f⟩ := packed l
    refine ⟨_, _, a, b, fun _ h => (f h).trans ?_⟩
    simp only [Pi.add_apply, bare]
    rw [add_right_comm, add_right_comm _ (u _)]

variable [Bell] [Oracle] [Trigger]

attribute [local instance] launch

@[instance_reducible] def cargo : Cargo :=
  cargoOf (Trigger.gear Signature.toManifest).choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.Bales.cargo

end

variable [Belt.Geometry]

lemma soft (l x) (h : x ∈ (Belt.base l).area) :
    NearCost l (readCloth (bed l)) x := by
  have s := (halo_area (map_base.reg _) h).stretch
  cases l with
  | main =>
    change Price _ (sector none _ - _)
    rw [Signature.toManifest.central s]
    exact Solid.direct false _ (stretch_belt s)
  | disk j =>
    rw [NearCost, Signature.rest j s]
    exact Solid.hearth j _ (stretch_belt s)

variable [Screw.Theory]

lemma sleeve (l x) (h : |tick l x| ≤ 20) : NearCost l (mood l) x := by
  have a := tick_area ((Price.ofNat 20).of_abs_le (h.trans (le_abs_self _)))
  cases l with
  | main => exact soft _ _ a
  | disk j =>
    have s := (halo_area (map_base.reg _) a).stretch
    have m := Signature.toManifest
    change Price _ ((Gear.screw j).pull (if j = 1 then sector none else venue _ ) _ - _)
    rw [m.lock, Screw.pull]
    split
    · rw [m.central (stretch_map _ s)]
      exact Solid.forecast j false _ (stretch_belt s)
    · rw [m.main (stretch_map _ s)]
      exact Solid.forecast j true _ (stretch_belt s)

lemma hot [Loop.Layout] [GenericTheory] [Ridge.Valid] [Atlas.Geometry] (l x) (h : x ∈ (Belt.base l).area) :
    NearCost l (venue l) x := by
  have m := Signature.toManifest
  have s := (halo_area (map_base.reg _) h).stretch
  cases l with
  | main =>
    rw [NearCost, m.main s]
    exact Solid.direct true _ (stretch_belt s)
  | disk j =>
    rw [NearCost, m.disk j s, Pi.add_apply, Solid.lit.zero h, add_zero]
    exact Solid.hearth j _ (stretch_belt s)

end Bales
end

/-!
## Wick regions

For actual main solutions we need actual conservation. Use the
real fuse. Even for burning off a flat error this requires:

* representative with exact support constraints
* clearance to routes and terminal.

Again we use trails at **constant pitch** on main. On private
disks, move vertically, throughout the relevant region.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage
open Ultra

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet]
variable {x y : KV 4}

lemma tick_score (l) : Score (tickPhase l) :=
  phase_score (Fleet.good l)

lemma tick_price (l) {r} (p : Price r (y-x)) :
    Price (r-s 410) (tickPhase l y - tickPhase l x) := by
  rw [tickPhase, phase, phase, sub_sub_sub_cancel_right]
  have reg := (Fleet.good l).regular
  -- actual max is priced by one coordinate
  obtain ⟨i, _, h⟩ := Finset.univ.exists_max_image (fun j => |y j-x j|) Finset.univ_nonempty
  have t := reg.pitch_lip y x _ (fun j => h j (Finset.mem_univ _))
  apply ((((Price.ofNat 100).mul (p.apply i).abs).div
    (pos_low reg.len)).mono (by rw [zero_add])).of_abs_le
  exact t.trans (le_abs_self _)

lemma Islands.down {w} (h : Islands w x) (e : y ∈ Canals.stack x) :
    Islands w y := by
  obtain ⟨i, h⟩ := h
  refine ⟨i, h.trans ?_⟩
  unfold tickPhase
  rw [← disk_depth (Fleet.good _), ← disk_depth (Fleet.good _)]
  exact vertical (Fleet.good _) e

lemma islands_mono {w v} (h : Islands w x) (e : w ≤ v) :
    Islands v x :=
  h.imp fun _ k => (mon_strictAnti.antitone e).trans k

lemma Band.tube {w} (h : Band w x) (p : 0 < w) :
    x ∈ (Fleet.naked .main).spine.tube :=
  high_tube (Fleet.good .main).regular.toSizes ((Price.of_mon h).high p)

section

variable [Belt.Geometry]

lemma Band.halo {w} (h : Band w x) (p : 0 < w) :
    Halo (Belt.base .main) x :=
  halo_area (map_base.reg _) (tube_area (Fleet.good _) (h.tube p))

omit [Forecast] [Fleet] in
lemma Water.close (h : Water x) :
    |AxK.srad x - 3| ≤ 0.000001 ∧ |x 3| ≤ 0.000001 :=
  h.choose_spec.close (map_base.reg _)

omit [Forecast] [Fleet] in
lemma Water.rad (h : Water x) : AxK.srad x ∈ Set.Ioo (11/4) 4 :=
  h.choose_spec.rad (map_base.reg _)

end

lemma Islands.water [GenericTheory] {w} (h : Islands w x) : Water x :=
  let ⟨i, h⟩ := h
  let g := Fleet.good (.disk i)
  ⟨_, halo_deep g (by rw [disk_depth g]; exact (mon_pos _).le.trans h)⟩

namespace Wick

def winding : ℝ := s 580

/-- Collar around the main junction (one side), with inner room. -/
def collar (active : Bool) (x) :=
  Band (s 579.1) x ∧ Cleared active (s 579.57) x

def waste (active : Bool) (x) :=
  collar active x ∨ Islands (s 472.1) x

lemma wet [Belt.Geometry] [GenericTheory] {b} (h : waste b x) : Water x := by
  rcases h with h|h
  · exact ⟨_, h.1.halo (by price [])⟩
  · exact h.water

open Canals hiding hull
open ZoomCalc.Cart

abbrev radius := winding/3

/-- Region at level `Q`, with margin around level `P`. -/
structure Wide (P Q : KV 4 → Prop) (W : Hy (Set (V 4))) : Prop where
  reg : Ev (Region W)
  outer {x : KV 4} : x ∈ hull W → Q x
  inner {x : KV 4} : P x → disc radius x ⊆ kernel W

omit [Forecast] [Ridge] [Loop] [Fleet] in
lemma wide_of_score [AxK.Theory] {P Q : KV 4 → Prop}
    {ι : Type} [Finite ι] {f : ι → KV 4 → K} (s : ∀ i, Score (f i))
    (o : ∀ i x, 0 ≤ f i x → Q x)
    (r : ∀ x, Q x → AxK.srad x ∈ Set.Ioo (11/4) 4)
    (k : ∀ x y, P x → y ∈ disc radius x → ∃ i, 0 < f i y) :
    ∃ W, Wide P Q W := by
  obtain ⟨W, reg, outside, inside⟩ := Score.level s
  refine ⟨_, reg, fun h => (outside h).elim (fun i t => o _ _ t), ?_⟩
  intro x p y h
  obtain ⟨i, t⟩ := k _ _ p h
  exact inside (r _ (o _ _ t.le)) ⟨_, t⟩

section
omit [Forecast] [Ridge] [Loop] [Fleet]

lemma clear_sub {U V : Set (KV 4)} {W} (c : Clear U W) (h : V ⊆ U) : Clear V W :=
  c.imp fun _ k x p => (k x p).mono_right h

lemma clear_of {r : ℝ} {W : Hy (Set (V 4))} {U : Set (KV 4)}
    (k : ∀ x ∈ U, disc r x ⊆ kernel W) : Clear U W := by
  refine ⟨r, fun x h => Set.disjoint_left.mpr fun y hy p => ?_⟩
  rw [show hull (fun [_] => Wᶜ) = (kernel W)ᶜ from hull_compl] at h
  exact h (k y p (mem_disc.mp hy).sub_symm)

lemma Wide.clear {P Q W} (w : Wide P Q W) {U} (h : ∀ x ∈ U, P x) : Clear U W :=
  clear_of (fun x p => w.inner (h x p))

end

abbrev thin := Band (s 579.15)
abbrev wide := Band (s 579.1)

lemma tick_high (l) (h : y ∈ disc radius x) :
    Price (s 579.8) (tickPhase l y - tickPhase l x) :=
  (tick_price l (mem_disc.mp h).price).mono (by unfold radius winding;price [])

omit [Forecast] [Ridge] [Loop] [Fleet] in
lemma higher {w v : ℝ} {a b : K} (h : mon w ≤ a) (p : Price (s 579.8) (b-a))
    (e : w < v) (f : w < s 579.8) : mon v < b := by
  have g := (abs_lt.mp (((Price.mon _).high e).sub (p.high f)).abs_lt_mon).2
  karith [h, g]

/-- Collar margin. -/
def room (x) :=
  min (mon (s 579.1) - tickPhase .main x) (tickPhase .main x - -mon (s 579.1))

lemma room_score : Score room :=
  ((Score.const _).sub (tick_score _)).lesser ((tick_score _).sub (.const _))

lemma room_outer (h : 0 ≤ room x) : wide x :=
  let ⟨u, v⟩ := le_min_iff.mp h
  abs_le.mpr ⟨sub_nonneg.mp v, sub_nonneg.mp u⟩

lemma room_inner (p : thin x) (h : y ∈ disc radius x) : 0 < room y :=
  have q : Price (s 579.15) (tickPhase .main y) :=
    (sub_add_cancel (tickPhase .main y) (tickPhase .main x)) ▸ ((tick_high _ h).mono (by price [])).add (Price.of_mon p)
  let ⟨u, v⟩ := abs_lt.mp ((q.high (show (s 579.1 : ℝ) < _ by price [])).abs_lt_mon)
  lt_min (sub_pos.mpr v) (sub_pos.mpr u)

variable [AxK.Theory] [Belt.Geometry]

lemma lane : ∃ W, Wide thin wide W :=
  wide_of_score (fun _ : Unit => room_score) (fun _ _ => room_outer)
    (fun _ h => (h.halo (by price [])).rad (map_base.reg _))
    (fun _ _ p h => ⟨(), room_inner p h⟩)

variable [GenericTheory]

lemma terminal : ∃ W, Wide (Islands (s 472)) (Islands (s 472.04)) W :=
  wide_of_score (fun i => (tick_score (.disk i)).sub (.const (mon (s 472.04))))
    (fun _ _ h => ⟨_, sub_nonneg.mp h⟩)
    (fun _ h => h.water.rad)
    (fun _ _ ⟨_, p⟩ h => ⟨_, sub_pos.mpr (higher p (tick_high _ h) (by price []) (by price []))⟩)

def seam (b : Bool) (x) := thin x ∧ Cleared b (s 579.55) x
def capture (b : Bool) (x) := seam b x ∨ Islands (s 472.04) x

lemma port (b) : ∃ W, Wide (capture b) (waste b) W := by
  let g := fun x => wasted b (tickPhase .main x)
  let f (l : Option Center) (x) := match l with
    | none => min (room x) (g x - mon (s 579.57))
    | some i => tickPhase (.disk i) x - mon (s 472.1)
  have a : Score g := by
    cases b
    · exact tick_score .main
    · simpa [g, wasted] using (Score.const 0).sub (tick_score .main)
  refine wide_of_score (f := f) ?_ ?_ (fun _ h => (wet h).rad) ?_
  · rintro (_|i)
    · exact room_score.lesser (a.sub (.const _))
    · exact (tick_score _).sub (.const _)
  · rintro (_|i) x h
    · obtain ⟨u, v⟩ := le_min_iff.mp h
      exact .inl ⟨room_outer u, sub_nonneg.mp v⟩
    · exact .inr ⟨_, sub_nonneg.mp h⟩
  · rintro x y (⟨p, c⟩|⟨i, p⟩) h
    · have e : Price (s 579.8) (g y - g x) := by
        cases b
        · exact tick_high _ h
        · simpa only [g, wasted, ↓reduceIte, neg_sub_neg] using (tick_high .main h).sub_symm
      exact ⟨none, lt_min (room_inner p h) (sub_pos.mpr (higher c e (by price []) (by price [])))⟩
    · exact ⟨some i, sub_pos.mpr (higher p (tick_high _ h) (by price []) (by price []))⟩

omit [Forecast] [Ridge] [Loop] [Fleet] [AxK.Theory] [Belt.Geometry] in
lemma through {P Q W} (w : Wide P Q W) (p : P x) :
    cube x (mon winding).sqrt ⊆ kernel W := by
  intro z h
  rw [K.sqrt_mon] at h
  exact w.inner p ((show Price _ (z-x) from fun i =>
    Price.of_mon ((Cart.size_le_iff.mp h).2 ⟨i, ()⟩)).high (by unfold radius winding;price []))

variable [ArcTheory] [IntegrationTheory] [StairTheory]
variable {b : Bool}

omit [AxK.Theory] in
lemma route {W} (w : Wide (capture b) (waste b) W) (p : capture b x) :
    RouteOK hZ (mon winding) W W x := by
  rcases p with ⟨h, c⟩|isle
  · have g := Fleet.good .main
    obtain ⟨z, t, k, u⟩ := trip g.regular.toRegular (naked_short g)
      (fun _ hb i => g.position.jac hb i 3 (by decide))
      (h.tube (by price []))
    have j {y} (e : (Fleet.naked .main).spine.pitch y = (Fleet.naked .main).spine.pitch x) :
        capture b y := .inl ⟨by unfold thin Band tickPhase phase;rw [e];exact h,
          by unfold Cleared tickPhase phase;rw [e];exact c⟩
    exact ⟨z, t, through w (j k), _, u.mono (fun _ h => through w (j h))⟩

  · have a : hZ ≤ 0.0001 := by
      have := Deck.tiny_scale 0.0001 (by norm_num)
      convert this.le using 1
      norm_num [map_ofNat]
    obtain ⟨l, r⟩ := isle.water.rad
    obtain ⟨y, z, r, t⟩ := trail_equator ⟨mon_pos _, a⟩
      (x := x) ⟨by karith [l], by karith [r]⟩ (Set.Subset.refl _)
    exact ⟨_, z, through w (.inr (isle.down ⟨r, by rw [z, abs_zero]; exact abs_nonneg _⟩)),
      _, t.mono (fun _ e => through w (.inr (isle.down e)))⟩

/-- Basin keeping the required shadows; additionally leaves clearance
for the representatives. -/
structure Port (active : Bool) (W D I : Hy (Set (V 4))) : Prop where
  basin : Ev (Basin h (d ^ winding) W D)
  waste {x : KV 4} : x ∈ hull W → Wick.waste active x
  clear : Clear {x | seam active x} W
  terminal : Wide (Islands (s 472)) (Islands (s 472.04)) I
  sub : Ev (I ⊆ D)

lemma port_exists [Canals.Theory] (b : Bool) : ∃ W D I, Port b W D I := by
  obtain ⟨I, i⟩ := terminal
  obtain ⟨S, a⟩ := port b
  have sym : Ev (Symm S) := a.reg.mono fun g => ⟨g.time, g.axial, g.rev⟩
  obtain ⟨W, g, s, k⟩ := voxel (Deck.scales winding (by unfold winding;price [])) Deck.tiny_scale a.reg sym
  have inside (x) (p : capture b x) : disc winding x ⊆ kernel W := by
    intro y h
    apply k x (route a p)
    unfold cube
    rw [K.sqrt_mon, K.sqrt_mon, ← mon_add]
    apply Cart.size_le_iff.mpr
    refine ⟨(mon_pos _).le, ?_⟩
    rintro ⟨j, ⟨⟩⟩
    exact (((mem_disc.mp h).apply j).mono (by unfold winding; price [])).abs_lt_mon.le

  refine ⟨_, _, _, g, fun h => a.outer (hull_mono s h), clear_of (fun x p => inside x (.inl p)), i, ?_⟩
  have term : Ev (I ⊆ terminus W) := at_terminus i.reg
    (g.mono fun t => ⟨t.time, t.axial, t.rev⟩) (by
      intro x h
      have p := i.outer h
      exact ⟨p.water.close.2.trans_lt (by karith), fun _ e =>
        inside _ (.inr (p.down e)) mem_disc_self⟩)
  exact (term.and s).mono fun ⟨u, v⟩ => by rwa [Set.inter_eq_left.mpr v]

end Wick
end

/-! ## Real solutions

The private solution only needs representation. For both of
the main solutions we seal to exact conservation. The sealing keeps
the symbol unchanged and gives exact support hypotheses; we can
therefore still import estimates via `Glaze` with no penalty.
-/

section
open scoped Extensions.Matrix
open Ultra ZoomCalc Ell Glide Stage EE.Spot
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design] [Forecast] [Block]

/-- Input to a real metric with cosmological constant `l`. -/
structure Meal where
  S : Hy FieldM
  H : Hy FieldV

def Meal.metric [Respond] (t : Meal) (l : Hy ℝ) : Hy FieldM :=
  cr h holeSpin l t.S t.H

def cosmo : Bool → Hy ℝ
  | true => 0
  | false => -3*m^2

abbrev Serves (w) (p : Plate) (t : Meal) (l : Hy ℝ) :=
  Glaze w p.lam p.S p.H l t.S t.H

omit [Forecast] in
lemma cosmo_reads (b) : Reads (platingCosmo b) (cosmo b) := by
  cases b
  · exact (Reads.ofNat 3).neg.mul ((mon_reads _).pow 2)
  · exact Reads.zero

omit [Forecast] in
lemma glaze_of {w} {p : Plate} (k : Works w p)
    {t : Meal} {l : Hy ℝ} (u : MatchesM p.S t.S) (v : MatchesV p.H t.H)
    (e : Reads p.lam l) : Serves w p t l :=
  ⟨k.china, u, v, e, k.tiny⟩

omit [Forecast] in
lemma serve [BoxTheory] {w} {p : Plate} (k : Works w p) {l : Hy ℝ} (e : Reads p.lam l) :
    ∃ t, Serves w p t l := by
  obtain ⟨_, u⟩ := BoxTheory.makeM k.china.forces
  obtain ⟨_, v⟩ := BoxTheory.makeV k.china.gauge
  exact ⟨⟨_, _⟩, glaze_of k u v e⟩

variable [Respond] [KRespond]

namespace Wick
open Room.Fuse

variable [Ridge] [Loop] [Fleet]

/-- Also the big disk source (carried for next years). -/
structure Tray extends Meal where
  D : Hy FieldM

abbrev Tray.g (t : Tray) (b : Bool) : Hy FieldM := t.toMeal.metric (cosmo b)

structure Filling (b : Bool) (x : Shot) (t : Tray) : Prop where
  result : Serves wageM x.plate t.toMeal (cosmo b)
  disk : MatchesM x.D t.D
  conserve : Ev (divDen (t.g b) t.S = 0)
  source {y} : y ∈ hull (Function.support t.S) → waste b y
  gauge {y} : y ∈ hull (Function.support t.H) → wide y
  hide {y} : y ∈ hull (Function.support t.D) → Islands (s 472.1) y

variable {b : Bool} {x : Shot} (r : Reflection b x)
include r

omit [Respond] in
lemma glaze {t : Meal} (u : MatchesM x.plate.S t.S) (v : MatchesV x.H t.H) :
    Serves wageM x.plate t (cosmo b) :=
  glaze_of r.works u v (show Reads x.lam (cosmo b) from r.cosmo.symm ▸ cosmo_reads b)

omit [Respond] in
lemma disk_glaze {T : Hy FieldM} (u : MatchesM x.D T) :
    Glaze wageM 0 x.D 0 0 T 0 :=
  ⟨r.disk, u, .zero, .zero, .zero⟩

variable [BoxTheory] [AxK.Theory]

omit [Respond] in
lemma cheap {T : Hy FieldM} (u : MatchesM x.S T) {n : ℕ} {q : ℝ}
    (b : n*q < Lane.main.startWt/2) :
    Ev (Y 0.01 h ((d^q)^n) T) := by
  have w : hVal ≤ wageM := by unfold wageM;price []
  have p : Lane.main.startWt/2 + 0.01*wageM ≤ Lane.main.startWt := by
    simp only [Lane.startWt, wageM]; price []
  filter_upwards [floated w r.seam (.zero) (price_y (r.small.mono p)) (.zero)
    u (.zero) b] with _ a
  rw [← Real.rpow_mul_natCast d_pos.le, mul_comm q]
  exact a.boundS

variable [Threshold] [SealTheory] [Kerr.BLTheory] [TransferTheory]

lemma sealing [Room.Fuse.Theory]
    {t : Meal} {T : Hy FieldM}
    (g : Serves wageM x.plate t (cosmo b)) (u : MatchesM x.D T)
    {W D : Hy (Set (V 4))}
    (basin : Ev (Basin h (d^winding) W D))
    (s : Ev (Function.support t.S ⊆ W))
    (i : Ev (Function.support T ⊆ D)) :
    ∃ F : Hy FieldM, MatchesM x.plate.S F ∧
      Ev (Function.support F ⊆ W ∧ divDen (cr h holeSpin (cosmo b) F t.H) F = 0) := by
  have sm : MatchesM x.S (fun [_] => t.S - T) := by
    simpa [Shot.plate] using g.matches_s.sub u
  have exp : ↑(5*tieLoss) * winding < Lane.main.startWt/2 := by
    simp only [tieLoss, winding, Lane.startWt]
    price []
  have bare : Ev (h^(0.38:ℝ) ≤ h^(0.01:ℝ)/2) := by
    have a := ((Reads.ofNat (A := K) 2).mul (mon_reads (hVal*0.38))).ev_lt (mon_reads (hVal*0.01))
      ((le_abs_self _).trans_lt ((((Price.ofNat 2).mul (Price.mon _)).high (by price [])).abs_lt_mon))
    exact a.mono fun p => by
      unfold h
      rw [← Real.rpow_mul d_pos.le, ← Real.rpow_mul d_pos.le]
      rw [le_div_iff₀' (by norm_num : (0:ℝ)<2)]; exact p.le
  have ready : Ev (Ready h holeSpin (cosmo b) t.S t.H T (d ^ winding) W D (t.metric (cosmo b))) := by
    have w : 4*wageM < winding := by unfold wageM winding; price []
    filter_upwards [g.small, (disk_glaze r u).small, cheap r sm exp, g.nominal w, s, i, basin, bare] with
      _ a c k n s i y l
    refine ⟨a.mono l, y, n, ?_, c.sourceS, s, i, k, c.boundS.mono ?_⟩
    · rw [Meal.metric, sub_self]
      exact Ell.X.zero.mono (pow_nonneg y.clearance.le _)
    · karith [l, a.nonneg]
  have warm : Hot wageM hZ Atlas.spin x.plate.lam x.plate.S x.plate.H
      h holeSpin (cosmo b) t.S t.H :=
    ⟨g.bench, (ExactPrice.mon _).low.mono g.floor, Atlas.spin_reads, g.reads, g.forces, g.gauge, g.matches_s, g.matches_h⟩
  obtain ⟨B, f⟩ := Theory.solve warm ⟨_, mon_reads winding, ExactPrice.mon _⟩ ready
    ⟨_, lt_add_one _, show KY _ _ (divDen x.plate.metric _) by rw [r.conserve];exact .zero⟩
  have m := g.matches_s.add (f.flat g.rate.tame u.tame r.conserve)
  rw [add_zero] at m
  exact ⟨_, m, (f.good.and s).mono fun ⟨p, s⟩ =>
    ⟨(Function.support_add ..).trans (Set.union_subset s p.support), p.equation⟩⟩

theorem fill [Belt.Geometry] [GenericTheory] [ArcTheory] [IntegrationTheory] [Canals.Theory]
    [Canals.StairTheory] [Room.Fuse.Theory] : ∃ t, Filling b x t := by
  obtain ⟨W, D, I, p⟩ := port_exists b
  obtain ⟨V, v⟩ := lane
  obtain ⟨S, m, s⟩ := BoxTheory.makeM_clear r.seam (p.basin.mono (fun h => h.toRegion))
    (clear_sub p.clear (fun _ h => r.source _ h))
  obtain ⟨H, n, h⟩ := BoxTheory.makeV_clear r.works.china.gauge v.reg (v.clear r.gauge)
  obtain ⟨T, d, k⟩ := BoxTheory.makeM_clear r.disk.forces p.terminal.reg (p.terminal.clear r.pit)
  have sub := (k.and p.sub).mono (fun ⟨i, j⟩ => i.trans j)
  obtain ⟨F, f, e⟩ := sealing r (glaze r (t := ⟨(fun [_] => S+T), H⟩) (m.add d) n) d p.basin
    ((s.and (sub.and p.basin)).mono fun ⟨s, i, p⟩ =>
      (Function.support_add ..).trans (Set.union_subset s (i.trans p.sub))) sub
  exact ⟨⟨⟨F, H⟩, T⟩, glaze r f n, d, e.mono (fun j => j.2),
    fun a => p.waste (Canals.hull_mono (e.mono (fun j => j.1)) a),
    fun a => v.outer (Canals.hull_mono h a),
    fun a => islands_mono (p.terminal.outer (Canals.hull_mono k a)) (by price [])⟩

end Wick

variable [Ridge] [Loop] [Fleet] [Radii.Spec] [RawFamily] [Freeze]

def Sparkling (j) (g : Hy FieldM) :=
  (∀ x, DrawsAt (Freeze.fire.spark j) g x) ∧ Ev (ContDiff ℝ ∞ g ∧ Rotor mz g)

class Breakfast where
  platter : Bool → Wick.Tray
  disk : Meal
  spark : Center → Hy FieldM
  main (b) : Wick.Filling b (Freeze.main b) (platter b)
  soft : Serves (s 473) Freeze.fire.plate disk 0
  sparkling (j) : Sparkling j (spark j)

@[instance_reducible] def cook
    [Solid] [Threshold] [Room.Fuse.Theory] [Belt.Geometry] [Canals.Theory] [Canals.StairTheory]
    [GenericTheory] [ArcTheory] [IntegrationTheory] [BoxTheory] [AxK.Theory]
    [SealTheory] [Kerr.BLTheory] [TransferTheory]
    [Ridge.Valid] [Screw.Theory] [Atlas.Geometry] [FourierTheory]
    [FilterTheory] [KBridgeTheory] : Breakfast :=
  let k b := Wick.fill (Solid.main b)
  have c := serve Solid.disk Reads.zero
  have e (j) : ∃ g, Sparkling j g :=
    Shutter.exposure (fun [_] => ⌈h ^ (-3 / 2 : ℝ)⌉₊) Round.mz_reads Round.mz_pos
      (Solid.lit.runs j) (Solid.lit.symm j) (Solid.lit.uniform j)
  ⟨_, _, _, fun b => (k b).choose_spec, c.choose_spec, fun j => (e j).choose_spec⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Bridge.cook

end

/-! ### Vacuum after sealing -/

open Ultra ZoomCalc Ell EE.Spot Filter Topology

lemma vac_congr {l : ℝ} {f g : FieldM} {x}
    (v : Fill.Vac l f x) (e : f =ᶠ[𝓝 x] g) : Fill.Vac l g x :=
  ⟨v.metric.congr e, by
    rw [← e.self_of_nhds, ← v.ricci]
    unfold ricci
    rw [dm_congr v.metric.nice e, ddm_congr v.metric.nice e, e.self_of_nhds]⟩

variable [Respond]

lemma vac_real {h a l : ℝ} {S : FieldM} {H : FieldV}
    (o : RawOK h) (s : Safe h a l S H)
    (c : divDen (cr h a l S H) S = 0) {x} (r : |Ax.srad x - 3| ≤ 0.45)
    (p : S x = 0) :
    Fill.Vac l (cr h a l S H) x := by
  let g := cr h a l S H
  let v := DeT.w g (Kerr.bl a) - H
  have cheap := o.gauge s (by rw [c];exact Y.zero)
  have zero : Set.EqOn v 0 belt := fun _ hy =>
    norm_le_zero_iff.mp ((cheap.bound _ hy).trans_eq (mul_zero _))
  obtain ⟨lo, hi⟩ := abs_le.mp r
  have b : belt ∈ 𝓝 x :=
    Ax.continuous_srad.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by karith [lo]) (by karith [hi]))

  have bx := mem_of_mem_nhds b
  have d : dv v x = 0 := (dv_congr (Cal.niceV.const _) (eventually_of_mem b zero.symm)).symm.trans (dv_const ..)
  have z : v x = 0 := zero bx
  have k : DeT.symD g v x = 0 := by
    ext i j; simp [DeT.symD, nablaCov, z, d, EE.nablaCov]
  have u := o.sol s
  have m := u.metric x bx
  rw [← u.solves bx, DeT.redDen, DeT.gaugeDen, k, EE.rev_zero, EE.raise_zero, smul_zero, sub_zero] at p
  exact ⟨m, (m.isMetric.einstein_zero_iff (Fintype.card_fin _) ..).mp
    ((m.isMetric.density_zero_iff l m.vol_ne.isUnit ..).mp p)⟩

open Glide
variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet]

variable {b : Bool} {x : Shot} {t : Wick.Tray}

lemma Wick.Filling.vac [KRespond] [Threshold] [SealTheory] (p : Wick.Filling b x t) :
    Ev (∀ y, |Ax.srad y - 3| ≤ 0.45 → t.S y = 0 → Fill.Vac (cosmo b) (t.g b) y) := by
  have k := p.result.bench
  filter_upwards [k.safe, k.fine, p.conserve] with _ s f e y
  exact vac_real (SealTheory.rawOK f) s e

omit [Respond] in
lemma Reflection.water [KRespond] [Belt.Geometry] [GenericTheory] (r : Reflection b x) :
    FromWater x.plate where
  S y hy := by
    rcases (Function.support_add ..) (show y ∈ Function.support (x.S + x.D) from hy) with a|i
    · exact ⟨_, (r.source _ a).1.halo (by price [])⟩
    · exact (r.pit _ i).water
  H _ h := ⟨_, (r.gauge _ h).halo (by price [])⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
