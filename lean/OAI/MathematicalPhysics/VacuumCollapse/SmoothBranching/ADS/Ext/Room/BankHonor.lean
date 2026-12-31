module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangeRally
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Bank.Printer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.AnnuityCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Crest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStageContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.SunlightSunExtra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Honoring the contracts for synthetic calls

For ADS `rell`, `rattach`. Filling the contracts
with the help of `Bank.Kit`.

First, the machinery (`CommonBank`):

* Closing over relay geometry and using the annular geometry at the
  same time, with one set of weather tests to cover ordinary widths,
  jumps and motion.
* Incorporating all the checks from the relay (assembling a single
  order to cover all our needs).
* Getting the annular pens too, with the exact same weather.
* We also use the relay rendering for incoming and outgoing checkpoints
  (`Curtain`, `Supper`).

Second, field conditions to pay for sharp widths:

* Improved widths outside the quiet region.
* Two sources of such widths: at startup and from the upper solution.
* Access to sharp-width cases for the synthetic construction by
  combining these with the lower data (`lease` theorems).
* Funding the bank: `MorningBank` (preparation); `StampBank` (first
  solves); `TripBank` (paired solves); `TomorrowBank` (for turnover).
  Also `ProvinceBank` for general use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Closing

It suffices to get

* suitability of the nominations for motion (`Travel`),
* geometry checks for the relay sector with our weather (`Returned`),
* the corresponding inner portfolio checks when needed (`Nest`).

Then everything reconciles even for both kinds of geometry at once.
-/

section
namespace Packet

open ZoomCalc Silo Silo.Passport Bank Zones Relay Stage Crown

section

private theorem inset_cases (k : Case) : ∀ r, k.hasRank r → r.val < 3 → k.morning := by
  cases k <;> decide

variable [Request] [Design] [Forecast] [Block] [Press] [T.Disk.Engine]
variable {k : Case} {a : Year.Cell}

theorem morning_of_inner (ha : a ∈ inner k.cells) : k.morning :=
  let h := mem_inner.mp ha
  inset_cases k _ (Case.mem_cells.mp h.1).2.1 h.2

theorem outer_all (h : ¬ k.morning) : outer k.cells = k.cells :=
  Finset.Subset.antisymm (fun _ ha => (mem_outer.mp ha).1) (fun _ ha =>
    (inner_or_outer ha).resolve_left fun g => h (morning_of_inner g))

theorem no_venue (ha : a ∈ inner k.cells) {j} : ¬ k.admits j :=
  fun hj =>
    let h := mem_inner.mp ha
    let g := hj.late _ (Case.mem_cells.mp h.1).2.1
    h.2.not_ge (le_trans (by decide : 3 ≤ 6) g)

end

variable [Request] [Design] [Forecast] [Block] [Zoom]

theorem inside_zero (p : Packet) q :
    (p.inside q).probes 0 = (hush p.hall p.y).quiet q := by
  unfold inside Hush.series
  dsimp only
  rw [Nat.cast_zero, zero_mul, add_zero]

variable [Desk] [Calendar] [Bell]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom] [Press] [T.Disk.Engine]
variable {p : Packet} {k : Case} {τ : K → K → Prop}

theorem pool_trails {a} (ha : a ∈ inner k.cells) :
    p.pool k τ ⊆ trails (hush p.hall p.y) (baseFee p.y) := by
  intro f h
  cases h with
  | echo _ h =>
    obtain ⟨x, rfl⟩ := h
    exact .inl ⟨x, fun _ => rfl⟩
  | venue b => exact (no_venue ha b.yes).elim
  | quiet _ h =>
    rw [inside_zero] at h
    exact .inr h

variable [D.Geo.Widget] [Relay.Head]

/-- Relay geometry assurances needed. -/
structure Returned (p : Packet) (k : Case) (τ : K → K → Prop) : Prop where
  stamp (s) : Outer (p.air k τ) (k.toll p.y) (films p k s) k.cells p.hall.ann
    p.encounters (k.toll p.y).η
  after : p.pair → (films p k .now).After (p.air k τ) (k.toll p.y) (outer k.cells)
    (films p k .ahead) (outer k.cells)
  back : k.round → ∀ s, ∀ a ∈ outer k.cells, ∀ v,
    Back (p.brochure k s) k.survey v a
  jump {u t z} : k.kick τ u t z → ∀ s, ∀ a ∈ outer k.cells, ∀ v,
    Look (p.brochure k s) k.survey a (calm v) (nos (v+u) t z)
  venue {j z} : p.Admit k j z → ∀ s, ∀ a ∈ outer k.cells,
    Moves (p.outside k j z) (p.brochure k s) k.survey (k.toll p.y) a
  annulus : k.hushed → ∀ {q}, p.entryFee ≤ q → ∀ s, ∀ a ∈ outer k.cells,
    Moves (p.inside q) (p.brochure k s) k.survey (k.toll p.y) a

variable [Aperture] [Vista] [Rider] [AlmanacTables]
attribute [local instance] inset
variable {i : ℤ} {pr : Province}

def Nest (p : Packet) (k : Case) (τ : K → K → Prop) : Prop :=
  (inner k.cells).Nonempty →
    ∃ c, Inner (p.air k τ) (k.toll p.y) (films p k .now) k.cells p.hall.ann p.encounters (k.toll p.y).η c

namespace Paper

variable (h : p.Paper k i pr τ)
include h

section
omit [Peaks] [Facia] [Keel] [Loom]

theorem agrees (s) : (p.brochure k s).hall = pr.hall :=
  (h.cash.event s).hall

theorem same (m : k.morning) (s) :
    p.brochure k s = p.brochure k .now := by
  cases s with
  | now => rfl
  | ahead =>
    exact congrArg (·.brochure k)
      (h.cash.solo fun a => Bool.noConfusion (a.symm.trans (h.prep m).solo))

private theorem wide (l : D.Geo.Wiring (vintage (p.brochure k .now))) :
    10 * (k.toll p.y).wide ≤ p.y.yaw := by
  have nw : 0 ≤ (k.toll p.y).wide :=
    mul_nonneg h.cash.valid.toll.fee_nonneg (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) nw)
    (l.fresh.seq.wide h.cash.valid.toll)

end

variable (r : p.Returned k τ)
include r

theorem after (a : p.pair) :
    (films p k .now).After (p.air k τ) (k.toll p.y) k.cells (films p k .ahead) k.cells := by
  have m : ¬ k.morning := fun m => Bool.noConfusion (a.symm.trans (h.prep m).solo)
  simpa only [outer_all m] using r.after a

theorem valid [D.Geo.Pair] (sp : p.Nest k τ) (s) :
    (films p k s).Valid (p.air k τ) (k.toll p.y) k.cells := by
  by_cases any : (inner k.cells).Nonempty
  · have m := morning_of_inner any.choose_spec
    obtain ⟨c, ic⟩ := sp any
    have e : films p k s = films p k .now :=
      congrArg (folio · k.survey) (h.same m s)
    rw [e]
    exact ic.merge (r.stamp _)
  · exact (r.stamp s).valid.mono fun _ a =>
      (inner_or_outer a).resolve_left fun b => any ⟨_, b⟩

variable [D.Geo.Warrant]

theorem look {u t z} (ok : k.kick τ u t z) (v s a) (ha : a ∈ k.cells) :
    Look (p.brochure k s) k.survey a (calm v) (nos (v+u) t z) := by
  rcases inner_or_outer ha with g | g
  · have m := morning_of_inner g
    obtain ⟨l⟩ := (h.prep m).wire
    rw [h.same m]
    exact Opening.look (h.prep m).toOpening l g _ _
  · exact r.jump ok s a g v

theorem back (rnd : k.round) (v s a) (ha : a ∈ (p.roster k).cells s) :
    Back (p.brochure k s) k.survey v a := by
  rcases inner_or_outer (p.chosen_le k s ha) with g | g
  · have m := morning_of_inner g
    obtain ⟨l⟩ := (h.prep m).wire
    rw [h.same m]
    exact Opening.back (h.prep m).toOpening l g _
  · exact r.back rnd s a g v

variable [D.Geo.Pair] [D.Geo.Echo] [D.Geo.Echo.SlideTheory] [QuietTheory]

theorem flights (sp : p.Nest k τ) : p.Flights k where
  outside b s a ha := r.venue b s a
    ((inner_or_outer ha).resolve_left fun g => no_venue g b.yes)
  inside hush _ e s a ha := by
    rcases inner_or_outer ha with g | g
    · have m := hush.morning
      obtain ⟨l⟩ := (h.prep m).wire
      rw [h.same m]
      exact Opening.moves (h.prep m).toOpening l g e (h.wide l) (h.valid r sp .now)
    · exact r.annulus hush e s a g

variable [ArcTheory] [ElemTheory] [Tabs.Theory] [Pen.Glass.Theory] [Rotate.GlassTheory]

theorem close [ProvinceBank] (a : p.Travel k) (sp : p.Nest k τ) : p.Purse k i pr τ ∧ p.Guards k := by
  refine ⟨?_, fun s _ ha => Portfolio.Valid.guarded (h.valid r sp s) ha⟩
  have test := test_of_valid h.cash.valid (h.valid r sp) (h.after r)
  have f := ProvinceBank.fence h.province
  rw [← h.agrees .now] at f
  refine ⟨h.cash.license (ProvinceBank.shelter h.province) test ?_ (h.back r), h.cash, h.lease,
    a.funds f (h.flights r sp) test, h.province, h.age⟩
  exact fun v _ _ _ ok => bounce_of_look (Test.sub test (fun _ => Voyage.echo ok)) (h.look r ok v)

end Paper
end Packet
end

/-!
## The returns from the relay

Travel via nominal widths and quiet behavior at preparation.
Then we pay the price for an order **with jumps and motion**.
-/

section
namespace Packet.Paper
open ZoomCalc Zones Relay Silo Silo.Passport Bank Stage Crown

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom] [Rider]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Inset]
variable [PiecerAll] [Rally] [Zones.SlideTheory]

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Packet} {k : Case} {τ : K → K → Prop} {i : ℤ} {pr : Province}

theorem travel (h : p.Paper k i pr τ) : p.Travel k where
  runs b := Rally.runs h.province h.cash.ensemble _ (b.yes.paid b.top h.age h.lease)
  ok hush _ e := (h.prep hush.morning).hush_ok e
  inner hush := (h.prep hush.morning).inner_routes h.cash

end Packet.Paper
end

section
namespace Packet
open ZoomCalc Relay Silo Silo.Passport Stage

variable [Request] [Design] [Forecast] [Block] [Press] [T.Disk.Engine]

theorem sector {k : Case} {a} (ha : a ∈ outer k.cells) {l} (hl : l = .main) :
    Silo.sector l a = .relay :=
  sector_relay.mpr ⟨(mem_outer.mp ha).2, hl⟩

theorem admits_cell {k : Case} {a} (ha : a ∈ outer k.cells) :
    a ∈ Press.cells k.survey.crop :=
  (mem_cells_relay (sector ha rfl)).mp (Case.mem_cells.mp (mem_outer.mp ha).1).1

variable [Bell] [Aperture] [Vista] [Grain] [Rider] [D.Geo.Widget] [Inset]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Packet} {k : Case} {τ : K → K → Prop} {i : ℤ} {pr : Province}

theorem Paper.main (h : p.Paper k i pr τ) (s) : (p.brochure k s).hall.lane = .main := by
  rw [(h.cash.event s).edition.hall]
  exact h.province.main

theorem Paper.subset (h : p.Paper k i pr τ) (s) : k.cells ⊆ all (p.brochure k s) k.survey := by
  rw [all, h.main]
  exact fun _ ha => (Case.mem_cells.mp ha).1

end Packet
end

section
namespace Packet
open ZoomCalc Silo Silo.Passport Bank Zones Relay Stage Crown Rotate

private theorem early {k : Case} : k.round → ¬k.upper ∧ ∀ r, k.hasRank r → r ≠ 9 := by
  cases k <;> decide

variable [Request] [Design] [Forecast] [Zoom]
variable {p : Packet} {k : Case} {τ : K → K → Prop}

private theorem spin_zero (b : Brochure) (r v) : CanSpin b r v v 0 0 :=
  ⟨fun _ _ => by
      rw [Iso.az_zero, Iso.pos_ident, Iso.m_ident, Matrix.transpose_one, one_mul, mul_one],
    ⟨by intros; rw [add_zero], by intros; rw [add_zero], by intros; rw [add_zero]⟩,
    fun h => (h rfl).elim⟩

namespace Still

variable (h : p.Still k τ)
include h

theorem rev (s) (rnd : k.round) {r} (hr : k.hasRank r) (v) :
    CanRev (p.brochure k s) r v v :=
  let w := early rnd
  ⟨fun x _ => (h.nom_still w.1 s).turn _ x, w.2 r hr, h.blank w.1 .., h.blank w.1 ..⟩

variable {u t z : K} (ok : k.kick τ u t z)
include ok

theorem spin (s) {r} (hr : k.hasRank r) (v) :
    CanSpin (p.brochure k s) r v (v+u) t z := by
  refine ⟨fun x _ => swing_of_kick (fun l => h.nom_still l s)
    (fun g => h.nom_time g s) ok v x, ?_, ?_⟩
  · by_cases g : k.upper
    · have e := h.graze_time g s u t (ok.1 g) v
      exact ⟨fun T R φ => (e T R φ).1, fun T R φ => (e T R φ).2.1, fun T φ => (e T 0 φ).2.2⟩
    · rw [h.blank g, h.blank g]
      exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro ne
    have w := early (Bool.eq_true_of_not_eq_false (mt ok.2 ne))
    exact ⟨w.2 r hr, h.blank w.1 .., h.blank w.1 ..⟩

theorem coda (s) {r} (hr : k.hasRank r) (v) :
    Coda (p.brochure k s) r (leap (calm v) (nos (v+u) t z)) := by
  intro w _
  rw [leap_zero]
  change CanSpin _ _ _ _ (_ - 0) (_ - 0)
  rw [sub_zero, sub_zero]
  unfold leap
  split
  · exact spin_zero ..
  · exact h.spin ok s hr v

end Still

variable [Block] [Press] [T.Disk.Engine]

def purchase (k : Case) : Lot :=
  ⟨k.survey, false, k.cells⟩

omit [Zoom] in
theorem rank {a} (ha : a ∈ outer k.cells) : k.hasRank a.rank :=
  (Case.mem_cells.mp (mem_outer.mp ha).1).2.1

variable [Desk] [Calendar]

def order (p : Packet) (k : Case) (i : ℤ) : Order :=
  ⟨p.ensemble k i, purchase k, purchase k, k.toll p.y⟩

variable [Bell] [Aperture] [Vista] [Grain] [Rider] [D.Geo.Widget] [Inset] [AlmanacTables]
variable {i : ℤ} {pr : Province}

namespace Paper

variable (h : p.Paper k i pr τ)
include h

theorem paid (s) : (purchase k).Paid (p.bill k i s) (k.toll p.y) :=
  ⟨fun _ => admits_cell, fun _ ha => h.cash.roomy s _ (rank ha)⟩

theorem rate : Order.Rate (k.toll p.y) p.y.year := by
  refine ⟨h.cash.valid.toll.charge_max, ?_⟩
  unfold Case.toll
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem ok : (p.order k i).OK pr := by
  refine ⟨h.cash.ensemble, ?_, fun _ => rfl, fun _ => ⟨rfl, Iff.rfl, ?_⟩, h.rate⟩
  · intro d
    cases d
    · exact h.paid .now
    · exact h.paid .ahead
  · change k.survey.crop ≠ .lite
    unfold Case.survey
    split <;> decide

theorem bill (s) : (p.bill k i s).OK pr :=
  h.cash.event s

section
variable {a : Year.Cell}

theorem back_outer [Sing] (rnd : k.round) (s) (ha : a ∈ outer k.cells) (v) :
    Back (p.brochure k s) k.survey v a := by
  unfold Back Brochure.stave Brochure.band Ticket.stave Ticket.band
  rw [sector ha (h.main s)]
  exact (Sing.rev h.province (h.bill s) (admits_cell ha)
    (h.cash.toStill.rev s rnd (rank ha) v)).weak

theorem jump_outer [Refrain] {u t z} (ok : k.kick τ u t z) (s)
    (ha : a ∈ outer k.cells) (v) {r}
    (q : Stave.Quality r (base (p.brochure k s).nom) (stave ((p.brochure k s).stave k.survey a))) :
    Look (p.brochure k s) k.survey a (calm v) (nos (v+u) t z) := by
  unfold Look Brochure.band Ticket.band
  unfold Brochure.stave Ticket.stave at q ⊢
  rw [sector ha (h.main s)] at q ⊢
  have m := Refrain.mirror (u := calm v) (v := nos (v+u) t z)
    h.province (h.bill s) (admits_cell ha)
    (by rw [calm_zero, calm_one, sub_zero, sub_zero]; exact h.cash.toStill.spin ok s (rank ha) v)
    q
  exact ⟨m.glass, m.twin⟩

end

theorem warm (m : k.hushed) : (p.order k i).Warm := by
  have e := h.prep m.morning
  refine ⟨e.solo, ⟨e.index, e.toOpening.age, e.cheap, e.contact⟩, ?_⟩
  intro d
  cases d <;> exact fun _ ha => m.rank _ (rank ha)

variable [Peaks]

theorem lane {j z} (b : p.Admit k j z) : (p.order k i).Lane j z := by
  have g := b.yes
  refine ⟨(g.zeroToll p.y).2, (g.zeroToll p.y).1, g.paid b.top h.age h.lease,
    g.cost p h.age Calendar.dw, ?_, ?_⟩
  · intro d; cases d <;> exact g.crop
  intro d; cases d <;> exact fun _ ha =>
    ⟨g.late _ (rank ha), (g.chooses _).symm.trans (rank ha)⟩

variable [Facia] [Keel] [Relay.Loom]

theorem policy {f} (hf : Voyage p k τ f) : (p.order k i).Policy f := by
  cases hf with
  | echo ok g =>
    obtain ⟨_, rfl⟩ := g
    refine .echo fun d => ?_
    cases d
    · exact fun _ ha => h.cash.toStill.coda ok .now (rank ha) _
    · exact fun _ ha => h.cash.toStill.coda ok .ahead (rank ha) _
  | venue b g =>
    obtain ⟨_, ha, rfl⟩ := g
    exact .lane (h.lane b) ha
  | quiet m g =>
    rw [inside_zero] at g
    obtain ⟨_, ha, rfl⟩ := g
    exact .hush (h.warm m) ha

variable [ProvinceBank] [ArcTheory] (a : p.Travel k)
include a

theorem covers : (p.order k i).Covers (p.air k τ) := by
  intro q hq
  obtain ⟨f, hf, rfl⟩ := hq.1.resolve_left hq.2
  refine ⟨f, ⟨h.policy hf, fun d => ?_⟩, rfl⟩
  have g := h.cash.solid (ProvinceBank.shelter h.province) (a.routes h.cash hf)
  cases d
  · exact g .now
  · exact g .ahead

variable [Sing] [Refrain] [Relay.Head] [Relay.Climate]

theorem returned : p.Returned k τ := by
  have w := Relay.Climate.warranty h.province h.ok
  have g := w.give (h.covers a)
  have st (s) : Outer (p.air k τ) (k.toll p.y) (films p k s) k.cells p.hall.ann
      p.encounters (k.toll p.y).η := by
    have eq : p.hall = pr.hall := (h.cash.event .now).hall
    rw [eq]
    cases s
    · exact g.outer true
    · exact g.outer false
  exact {
    stamp := st
    after := g.after
    back rnd s _ ha := h.back_outer rnd s ha
    jump ok s _ ha v := h.jump_outer ok s ha v ((st s).valid.each ha).quality
    venue b s := by
      cases s
      · exact w.lane (h.lane b) true
      · exact w.lane (h.lane b) false
    annulus m _ e s := by
      cases s
      · exact w.hush (h.warm m) _ e true
      · exact w.hush (h.warm m) _ e false
  }

end Paper

end Packet
end

/-!
## Annular credentials; common bank
-/

section
open ZoomCalc Silo Silo.Passport Bank Zones Relay Stage

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom] [Rider]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [D.Geo.Pair] [D.Geo.Warrant] [ProvinceBank]
variable [QuietTheory] [ArcTheory] [ElemTheory]

namespace Packet.Paper

variable [Inset] [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Packet} {k : Case} {i : ℤ} {pr : Province} {τ : K → K → Prop}

theorem nest (h : p.Paper k i pr τ) (a : p.Travel k) : p.Nest k τ := by
  intro any
  have e := h.prep (morning_of_inner any.choose_spec)
  obtain ⟨l⟩ := e.wire
  have t := h.cash.valid.toll
  have margin : MarginD (vintage (p.brochure k .now)) k.survey.mild k.cells
      (k.toll p.y) (k.toll p.y).η :=
    .self l.fresh.seq t e.charge ⟨t.fee_nonneg.trans t.fee_max, le_rfl⟩ _
  have hs := ProvinceBank.shelter h.province
  refine ⟨_, inner_file (l := l) (h.subset _) ?_ margin ⟨temper_valid _ _, ?_, ?_⟩⟩
  · exact ⟨h.cash.base_healthy hs _, (h.cash.base_width hs _).mono' h.cash.stipend_le,
      fun z _ hx => e.sky_quiet h.cash.toStill z hx⟩
  · intro q hq
    obtain ⟨_, hf, rfl⟩ := hq.1.resolve_left hq.2
    exact h.cash.solid hs (a.routes h.cash hf) .now
  · intro _ ha
    exact Opening.fair e.toOpening l ha (pool_trails ha) _ margin.limit

end Packet.Paper

variable [D.Geo.Echo] [D.Geo.Echo.SlideTheory] [Tabs.Theory]
variable [PiecerAll] [Rally] [Sing] [Refrain] [Relay.Climate] [Zones.SlideTheory]
variable [Pen.Glass.Theory] [Rotate.GlassTheory]

attribute [local instance] inset

theorem Bank.commonBank : CommonBank where
  draw h := h.close (h.returned h.travel) h.travel (h.nest h.travel)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Bank.commonBank

/-!
## Real readers

Using the relay renderers to connect lobby data for the real
pictures at incoming and outgoing checkpoints.
-/

section
namespace Bank
open Ultra ZoomCalc Silo Harbor Station Stage Stage.Scenario Relay
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista]
variable [Grain] [Peaks] [Facia] [Keel] [Relay.Loom] [Rider]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Inset] [Relay.Head]
variable [Treaty] [CommonBank] [Pen.Glass.Theory]
variable [AlmanacTables]

section

variable [Zoom] [Desk] [Calendar]

private theorem skim {p : Packet} {k i pr τ} (h : p.Purse k i pr τ)
    (hk : ¬ k.morning)
    (margin : p.hall.Margin p.y.X p.y.x)
    (lane : ∀ [UIdx], p.now.print.hall.lane = .main) :
    Skim p k := by
  have w := h.paper hk
  have guards := (CommonBank.draw w).2
  have good : p.y.leaflet.Good p.y.year :=
    ⟨rfl, margin.X_pos, margin.X_exact⟩
  intro l hl
  refine Ticket.lobbyRender _ h.cash.ensemble.y.edition.date good hl.nom
    (fun a ha => guards .now a ha 0) ?_
  intro a ha
  have mem : a ∈ Passport.outer k.cells := by rwa [Packet.outer_all hk]
  simp only [Ticket.stave, Ticket.band, staveRaw, bandRaw, Packet.sector mem (w.main .now),
    lane, Packet.sector mem rfl]
  exact Treaty.render h.province h.cash.ensemble.y _ _ hl _ _ (Packet.admits_cell mem)

end

variable [T.Glide.Early] [RSky.Lamp] [Morn] [Shed] [Backdrop] [DawnStock] [Ell.KRespond]
variable [Warden.Archive] [Script] [Cast] [Ell.Respond]
variable [FrontTheory] [Warden.RepairTheory] [T.Glide.Safe] [SunTheory]

attribute [local instance] brief

theorem curtain [NomNow] [NowTheory] [DawnProgram] [BoxOffice] [StampBank] :
    Curtain where
  picture hl h := picture_now hl h fun k hk =>
    skim (StampBank.purse hl hk) (by simp [hk.1]) (bearing_now h).margin
      (by intro; rw [(bearing_now h).ticket]; exact hl)

theorem supper [NomNext] [NewStock] [Written] [ExitTheory] [Station.After] [TomorrowBank] :
    Supper where
  picture hl := picture_tomorrow hl fun k hk =>
    skim (TomorrowBank.purse hl hk) (by simp [hk.1]) bearing_tomorrow.margin
      hl

end Bank
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Bank.curtain SmoothBranching.ADS.Ext.Room.Bank.supper

/-! ## Field conditions -/

/-!
## Widths outside the quiet region

For the sharper calls in ADS `rell`, `rattach`, nominations must
support some improved widths away from the quiet region and good
equatorial behavior. We give lemmas for maintaining these conditions
after resetting metrics near the annulus, freezing the spectator,
and so on.
-/

section
namespace Bank
open ZoomCalc AxK Relay Zones

variable [Request] [Design] [Block] [Zoom]

variable {h : Hall K} {dw : ℝ}

theorem Fence.ink (f : Fence h dw) (wall g) (x) (hx : Recess h x) :
    inkpatch h wall g x = g x :=
  inkpatch.outer _ _ f.pos ((mul_le_of_le_one_left (pow_nonneg f.pos.le _) (by norm_num)).trans hx.1)

private theorem space (f : Fence h dw) : Wage.sp dw ≤ feeSpace dw :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) f.nonneg

omit [Request] [Design] [Block] in
private theorem main_region {x} (hx : 0.075 ≤ h.R x) : 0.04 ≤ h.R x :=
  le_trans (by norm_num) hx

/-! ### Upper nomination -/

structure Stellar (h : Hall K) (dw : ℝ) (μ : K) (n : K → Cloth K) : Prop where
  sharp : SharpSun dw h.s μ n
  extra (x) (hx : 0.075 ≤ h.R x) (v) :
    Hol (Function.uncurry n) (disc (feeSpace dw) (v, x))
  top : DawnTop dw h.d h.m h.s n

variable {μ : K}

namespace Stellar

variable {n n' : K → Cloth K}

theorem congr (f : Fence h dw) (a : Stellar h dw μ n)
    (e : ∀ v x, Recess h x → n' v x = n v x) : Stellar h dw μ n' where
  sharp v x hx := (a.sharp v x hx).congr (by
    intro p hp
    have h₁ := f.disc (main_region hx.1) (disc_anti (space f) hp.1)
    exact (e _ _ (f.main (by rw [f.radial]; exact h₁))).symm)
  extra x hx v := (a.extra x hx v).congr (by
    intro p hp
    have h₁ := f.disc (main_region hx) (High.snd (disc_anti (space f) hp))
    exact (e _ _ (f.main h₁)).symm)
  top := {
    equator p hp q v i hi := by
      simp only [Harbor.chart, e _ _ (f.main (f.collar hp))]
      exact a.top.equator p hp q v i hi
    variation ht p hp v w u z := by
      rw [e v _ (f.main (f.collar hp)), e w _ (f.main (by rw [f.radial]; exact f.collar hp))]
      exact a.top.variation ht p hp v w u z }

theorem ink (f : Fence h dw) (a : Stellar h dw μ n) (wall) :
    Stellar h dw μ (fun v => inkpatch h wall (n v)) :=
  a.congr f fun _ => f.ink _ _

theorem pin (a : Stellar h dw μ n) (w) : Stellar h dw μ (fun _ => n w) where
  sharp _ x hx := by
    intro p hp hd
    refine (a.sharp w x hx).arc (hp.fst.pair ((Arc.const w).pair hp.snd.snd)) ?_
    intro t ht
    exact ⟨(hd ht).1, High.pair (by rw [sub_self]; exact .zero) (High.snd (hd ht).2)⟩
  extra x hx _ := by
    intro p hp hd
    refine (a.extra x hx w).arc ((Arc.const w).pair hp.snd) ?_
    intro t ht
    exact High.pair (by rw [sub_self]; exact .zero) (High.snd (hd ht))
  top := {
    equator p hp q _ := a.top.equator p hp q w
    variation ht p hp _ _ := a.top.variation ht p hp w w }

end Stellar

/-! ### Widths at the beginning -/

structure EarlyWidth (h : Hall K) (g : Cloth K) : Prop where
  main (x) (hx : 0.04 ≤ h.R x) : Hol g (disc T.sVal x)
  hood (x) (hx : (2 : K) ≤ |x 3|) : Hol g (disc 0 x)

variable {g g' : Cloth K}

theorem EarlyWidth.congr (f : Fence h 1) (a : EarlyWidth h g)
    (e : ∀ x, Recess h x → g' x = g x) : EarlyWidth h g' where
  main x hx := (a.main x hx).congr fun _ hy =>
    (e _ (f.main (f.disc hx (by rw [Wage.sp, one_mul]; exact hy)))).symm
  hood x hx := (a.hood x hx).congr fun _ hy => (e _ (f.hood hx hy)).symm

omit [Request] [Design] [Block] in
theorem lift_fixed {x : KV 4} {s : ℝ} (hg : Hol g (disc s x)) (v : K) :
    Hol (Function.uncurry fun _ => g) (disc s (v, x)) :=
  hg.comp Hol.id.snd fun _ hd => High.snd hd

theorem EarlyWidth.stellar
    (equator : ∀ p, p 3 = 0 → ∀ i, i ≠ 2 → Harbor.chart polar g p 2 i = 0)
    (angle : Hol rotM (disc 0 0))
    (f : Fence h 1) (a : EarlyWidth h g)
    (toric : ∀ x, ToricAt g x) :
    Stellar h 1 μ (fun _ => g) := by
  have e1 : T.sVal ≤ feeSpace 1 := by simpa only [Wage.sp, one_mul] using space f
  have e2 : 0 ≤ feeAngle 1 := by unfold feeAngle; positivity
  have hol x (hx : 0.075 ≤ h.R x) := (a.main x (main_region hx)).mono (disc_anti e1)
  refine ⟨?_, fun x hx => lift_fixed (hol x hx), ?_, ?_⟩
  · intro v x hx p hp hd
    have m := angle.arc hp.snd.snd.snd (fun _ ht =>
      High.mono (High.snd (High.snd (hd ht).2)) e2)
    have d := (hol x hx.1).arc hp.fst (fun _ ht => (hd ht).1)
    have t : Arc (fun t => (rotM (p t).2.2.2).transpose) := fun i j => m j i
    exact ((m.matMulZ d).matMulZ t).congr fun _ _ =>
      ((toric _).time _ |>.trans ((toric _).axial _)).symm
  · intro p _ q v i hi
    rw [equator p q i hi, abs_zero]
    exact mul_nonneg f.mass.le (K.sqrt_nonneg _)
  · intro _ p _ v w u z
    rw [(toric _).time _, (toric _).axial, sub_self]
    exact Price.zero

end Bank
end

/-! ### The upper-side starting fields -/

section
namespace Bank
open ZoomCalc Zones Silo Harbor Station Stage Stage.Scenario Relay
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [T.Glide.Early] [Bell]

structure AtDawn : Prop where
  width : EarlyWidth dawnHallK dawnNom
  agrees (x) (hx : 0.03 ≤ dawnHallK.R x ∨ (1 : K) ≤ |x 3|) :
    dawnNom x = dawnVenueK x
  stellar (μ) : Stellar dawnHallK 1 μ dawn.nom

variable [AlmanacTables] [RSky.Lamp] [Morn] [Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond]
variable [Script] [Cast]
variable [z : Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

abbrev Tall (n : K → Cloth K) : Prop := Stellar hall Calendar.dw Calendar.slow n

omit [T.Glide.Early] in
theorem next_hi [NomNext] (f : Fence hall Calendar.dw) (s : Tall sun) :
    Tall nextOffice.hi.nom :=
  s.ink f quietWall

omit [T.Glide.Early] in
theorem tomorrow_hi [NomNext] (f : Fence hall Calendar.dw) (s : Tall sun) :
    Tall (nextOffice.pin 0).hi.nom :=
  (next_hi f s).pin 0

variable [Warden.Archive] [NomNow] [NowTheory] [FrontTheory] (hl : lane = .main)
include hl

theorem now_hi (d : AtDawn) (f : Fence hall Calendar.dw) (s : Tall sun) :
    Tall nowOffice.hi.nom := by
  by_cases hy : (slip 0).age = 0
  · have e := Calendar.today.early (hy ▸ by decide)
    have := Scenario.zoom e
    subst z
    rw [nowOffice_first hy, NowTheory.current_dawn hy hl]
    change Tall dawn.nom
    rw [Tall, FrontTheory.hall_dawn e hl, Calendar.dw_early e]
    exact d.stellar _
  · have hn : nowOffice.hi.nom = (fun v => inkpatch hall quietWall (sun v)) := by
      funext v
      exact ite_eq_right hy
    rw [hn]
    exact s.ink f _

omit [FrontTheory] in
theorem now_lo (d : AtDawn) (hy : (slip 0).age = 0)
    (x : KV 4) (hx : (2 : K) ≤ |x 3|) (v) :
    Hol (Function.uncurry nowOffice.lo.nom) (disc Wage.basement (v, x)) := by
  have := Scenario.zoom (Calendar.today.early (hy ▸ by decide))
  subst z
  rw [nowOffice_first hy, NowTheory.current_dawn hy hl]
  exact (lift_fixed (d.width.hood x hx) v).mono (disc_anti (by eprice []))

end Bank
end

/-!
## Qualifying for sharp motion tests

Sharper nominations on the upper side; on the lower side, using
chamber widths for the incoming twin in the first year. Away from
this first year the move to the next nomination has widened the
allowed widths. See ADS `rell`, `rattach`.
-/

section
open ZoomCalc Relay Zones CapStage Crown Bank
open Silo Harbor Station Ext.Stage Crown.Stage

namespace Packet

private def stand : Bool → Stand
  | false => .now
  | true => .ahead

variable [Request] [Design] [Forecast] [Zoom]

private theorem day (p : Packet) (k : Case) (dw : ℝ) (d : Bool) :
    (p.coupon k dw).day d = p.brochure k (stand d) := by cases d <;> rfl

variable [Block] [Desk] [Calendar]

private theorem cheap (y : Slip) (he : y.age ≠ 0) : tankWidth y ≤ Wage.lower Calendar.dw y := by
  rw [tankWidth, Wage.lower, ite_eq_right he, ite_eq_right he]
  rcases le_total 0 y.old with h | h
  · exact le_trans (by eprice [h]) (le_max_right _ _)
  · exact le_trans (by eprice [h, Calendar.dw_nonneg]) (le_max_left _ _)

variable [Bell] [Grain]

/-- Polar widths. -/
def Beneath (g : K → Cloth K) : Prop :=
  ∀ x, belt 0.385 x → hood (K.real Grain.p) 0.625 x → ∀ v,
    Hol (Function.uncurry g) (disc Wage.basement (v, x))

/-- Improved widths needed for renewal. -/
structure Lifted (p : Packet) : Prop where
  hi (s) : Stellar p.hall Calendar.dw Calendar.slow (p.source s).hi.nom
  lo : p.y.age = 0 → Calendar.dw = 1 ∧ ∀ s, Beneath (p.source s).lo.nom

variable {p : Packet} {k : Case} {i : ℤ} {pr : Province} {τ : K → K → Prop}

private theorem Lifted.sky (a : p.Lifted) (hk : k.upper) :
    (p.coupon k Calendar.dw).Upper Calendar.slow := by
  have e d : Stellar p.hall Calendar.dw Calendar.slow
      ((p.coupon k Calendar.dw).day d).nom := by
    rw [day, brochure, Office.brochure_hi _ hk]
    exact a.hi _
  exact ⟨fun d => (e d).sharp, fun d => (e d).extra, fun d => (e d).top⟩

variable [AlmanacTables] [Aperture] [Vista]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

private theorem Lifted.earth (a : p.Lifted) (c : p.Cash k i pr τ) (hk : k.lower) :
    (p.coupon k Calendar.dw).Lower := by
  let f := p.coupon k Calendar.dw
  have hn : k.upper = false := by simp [Case.lower] at hk; exact hk.2
  have roof (hy : p.y.age = 0) d : Beneath (f.day d).nom := by
    unfold f
    rw [day, brochure, Office.brochure_lo _ hn]
    exact (a.lo hy).2 _
  refine ⟨?_, ?_, fun hy d => roof hy d⟩
  · intro d v
    rw [day]
    have hn' : ¬k.upper := by simp [hn]
    exact congrArg₂ Ledger.mk ((c.nom_still hn' _).const v 0)
      ((c.blank hn' _ _).trans (c.blank hn' _ _).symm)
  · intro d x hx hy v
    change Hol (Function.uncurry (f.day d).nom) (disc (Wage.lower Calendar.dw p.y) (v, x))
    by_cases h : p.y.age = 0
    · refine (roof h d x hx hy v).mono (disc_anti ?_)
      rw [(a.lo h).1, Wage.lower, ite_eq_left h]
      eprice []
    · have w : UniformZ (p.stipend k Calendar.dw) (Function.uncurry (f.day d).nom) := by
        cases d
        · exact c.ensemble.y.taut.width
        · exact c.ensemble.z.taut.width
      rw [stipend, ite_eq_left hk] at w
      exact (w.hol (v, x)).mono (disc_anti (cheap _ h))

theorem Lifted.lease (a : p.Lifted) (c : p.Cash k i pr τ) (hk : ¬ k.morning) :
    p.Lease k Calendar.dw Calendar.slow :=
  ⟨fun hm => (hk hm).elim, a.sky, a.earth c⟩

end Packet

namespace Bank

variable [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
variable [Grain]

section

variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

theorem AtDawn.lease (d : AtDawn) {k : Case} (hk : k.morning) :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    (morningPacket.Cash k 0 .dawn fun _ _ => True) →
    morningPacket.Lease k Calendar.dw Calendar.slow := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  intro c
  have h : ¬ k.upper ∧ ¬ k.lower := by cases k <;> first | decide | contradiction
  refine ⟨fun _ => ?_, fun e => (h.1 e).elim, fun e => (h.2 e).elim⟩
  have e : (morningPacket.coupon k Calendar.dw).y = dawn := Office.brochure_one _ _
  have m : (shadowCard dawn.print).venue = dawnVenueK :=
    congrArg (·.venue) c.ensemble.y.card
  exact {
    age := Dawn.age .main
    solo := rfl
    fixed := by rw [e]; intro; rfl
    blank := by rw [e]; rfl
    dawn := by rw [e]; exact fun x hx => lift_fixed (d.width.main x hx)
    hood := by rw [e]; exact fun x hx => lift_fixed (d.width.hood x hx)
    venue := by rw [e, m]; exact d.agrees }

end

open Stage.Scenario Packet
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [AlmanacTables] [RSky.Lamp] [Morn] [Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond]
variable [Script] [Cast]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
variable (f : Fence hall Calendar.dw) (s : Tall sun)
include f s

omit [T.Glide.Early] in
theorem tomorrow_lifted [NomNext] [NewStock] : tomorrowPacket.Lifted where
  hi st := by cases st <;> exact tomorrow_hi f s
  lo := by
    intro hy
    exfalso
    change (slip 1).age = 0 at hy
    have h := Calendar.today.age_next
    rw [zero_add, hy] at h
    omega

variable [Warden.Archive] [NomNow] [NowTheory] [FrontTheory]
variable (d : AtDawn) (hl : lane = .main)
variable (high : ∀ x, belt 0.385 x → hood (K.real Grain.p) 0.625 x → (2 : K) ≤ |x 3|)
include d hl high

theorem single_lifted : singlePacket.Lifted where
  hi st := by cases st <;> exact now_hi hl d f s
  lo := by
    intro hy
    change (slip 0).age = 0 at hy
    refine ⟨Calendar.dw_early (Calendar.today.early (hy ▸ by decide)), ?_⟩
    intro st x hx hh
    cases st <;> exact now_lo hl d hy x (high x hx hh)

theorem double_lifted [NomNext]
    (twin : (slip 0).age = 0 → Beneath (fun _ => twinMist)) : doublePacket.Lifted := by
  have a := single_lifted f s d hl high
  constructor
  · intro st
    cases st with
    | now => exact a.hi .now
    | ahead => exact next_hi f s
  · intro hy
    refine ⟨(a.lo hy).1, ?_⟩
    intro st
    cases st with
    | now => exact (a.lo hy).2 .now
    | ahead =>
      intro x hx hh v
      refine (twin hy x hx hh v).congr ?_
      intro p hp
      have h := f.hood (high x hx hh) (High.mono (High.snd hp) (by eprice []))
      exact (f.ink _ _ _ h).symm

end Bank
end

/-!
## Wide skies at dawn

At dawn we have crisp nominations on the chambers and good
equatorial behavior in the needed region. These guarantees can
be inherited from the venue; a fence separates us from the quiet
repair. See ADS `rell`, `rattach`.
-/

section
namespace Bank

open ZoomCalc AxK Silo

section

open Harbor
open scoped Harbor.Gear

variable [Request] [Design] [Block] [Gear]

/-- Reversal through any equatorial point: on polar slots it fixes
the radial direction and negates the other three. -/
private theorem equator {g} (t : ∀ x, ToricAt g x) (r : ∀ x, ReversibleAt g x)
    (x) (hx : x 3 = 0) (i) (hi : i ≠ 2) : chart polar g x 2 i = 0 := by
  have same : chart polar g (polarRev x) = chart polar g x := by
    calc
      _ = chart polar g (AxK.shiftZ (-x 1 - x 1) (shiftT (-x 0 - x 0) x)) := by
        congr 1
        change vec4 _ _ _ _ = vec4 (x 0 + _) (x 1 + _) (x 2) (x 3)
        rw [add_sub_cancel, add_sub_cancel, hx, neg_zero]
      _ = _ := (polar_shift_long (t _) _).trans (polar_shift_time (t _) _)
  let d (j : Fin 4) : K := if j = 2 then 1 else -1
  have e : (Matrix.diagonal d).mulVec = polarRev := by
    funext x i
    rw [Matrix.mulVec_diagonal]
    fin_cases i
    · exact neg_one_mul _
    · exact neg_one_mul _
    · exact one_mul _
    · exact neg_one_mul _
  have m : chart (Matrix.diagonal d).mulVec (chart polar g) x = chart polar g x :=
    chart_square (holMul _) (hol_rev.atZ .univ) (polar_holAt _) (polar_holAt _)
      (.of_forall fun _ => by rw [e, polar_polarRev]) (reversible_iff.mp (r _))
  rw [chart, jac_mul, e, same, Matrix.diagonal_transpose] at m
  have a := congrFun (congrFun m 2) i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at a
  simp only [d, ite_eq_right hi, ↓reduceIte, one_mul, mul_neg_one] at a
  linarith only [a]

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [T.Glide.Early]

private theorem s_eq : dawnHallK.s = T.sZ := T.sZ_reads.of_eq

private theorem range :
    0 < dawnHallK.s ∧ Low T.sVal dawnHallK.s := by
  rw [s_eq]
  exact ⟨mon_pos _, (ExactPrice.mon _).low⟩

private theorem gap {x} (hx : 0.04 ≤ dawnHallK.R x) :
    Low T.sVal (|AxK.srad x - T.Magnitude.base.rad| + |x 3|) := by
  have l := range.2.div (Price.ofNat (A := K) 1000) (by norm_num)
  rw [sub_zero] at l
  refine l.of_abs_le ?_
  rw [abs_of_pos (div_pos range.1 (by norm_num))]
  refine le_trans ?_ (le_abs_self _)
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  refine le_trans ?_ (le_abs_self _)
  have e := (le_div_iff₀ range.1).mp hx
  have g : T.Magnitude.base.rad = 3 + dawnHallK.s * 0.005 := by
    unfold T.Magnitude.rad
    congr 2
    · exact s_eq.symm
    · norm_num [ridgeR, map_ofNat]
  rw [g]
  change _ ≤ srad x - 3 at e
  linarith only [e, range.1]

variable [Bell]

class DawnField : Prop where
  dawn : AtDawn

variable [T.Bridge.Outlook]

omit [Bell] in
private theorem width : EarlyWidth dawnHallK dawnVenueK :=
  let r := (T.Bridge.Outlook.view .main).range
  { main := fun x hx => r.crisp _ (by eprice []) (by rw [one_mul]) (gap hx)
    hood := fun x hx => r.crisp _ le_rfl (by eprice []) <|
      (ExactPrice.one (A := K)).low.of_abs_le (by
        rw [abs_one]; exact le_trans (le_trans (by norm_num) hx)
          ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))) }

open Relay

omit [Aperture] [Vista] [T.Glide.Early] [T.Bridge.Outlook] in
private theorem dawn_dw :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    Calendar.dw = 1 := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  have e : (Calendar.slip 0).age = 0 := Dawn.age .main
  exact Calendar.dw_early (Calendar.today.early (e ▸ by decide))

theorem dawnField [Rider] [DawnCordial] [ProvinceBank]
    [Warden.RepairTheory] [T.Fill.DawnHub] [ElemTheory] [Harbor.Gear] :
    DawnField := by
  constructor
  have f : Fence dawnHallK 1 := by
    let := Dawn.desk .main
    let := Dawn.calendar .main
    let := AlmanacTables.dummy
    have e : Calendar.dw = 1 := dawn_dw
    rw [← e]; exact ProvinceBank.fence DawnCordial.ok
  have v := (T.Bridge.Outlook.view .main).firm
  have angle : Hol rotM (disc 0 0) := by
    intro b hb hd
    simp only [← Rotate.Iso.azMat_eq_rotM]
    exact Rotate.Iso.azMat_arc hb hd
  have g := T.Fill.DawnHub.holds
  have eq : ∀ x, Recess dawnHallK x → dawnNom x = dawnVenueK x :=
    fun x h => (Warden.RepairTheory.law g.regular.toRegular _).outer x h.2
  exact {
    width := width.congr f eq
    agrees := fun x h => eq x (h.elim f.main f.far)
    stellar := fun _ =>
      (width.stellar (equator (v.toric rfl) (v.rev rfl)) angle f (g.toric rfl)).congr f
        (fun _ => eq)
  }

end Bank
end

/-! ## Safety conditions from the relay parameters -/

section
namespace Bank

open ZoomCalc AxK Relay Stage Silo Zones

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
variable [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

section

variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} (h : p.Depot)
include h

private theorem setback {x} (hx : |p.hall.level x| ≤ p.hall.d ^ s 630) :
    p.hall.off x ≤ -1 :=
  (h.main_tiny (((le_abs_self _).trans hx).trans
    (le_mul_of_one_le_left (pow_nonneg h.d_pos.le _) (by norm_num)))).2.2

private theorem center (x) (hx : |p.hall.level x| ≤ p.hall.d ^ s 610) :
    repairK p.hall.ann p.venue x = p.hall.ann.gCart x := by
  obtain ⟨_, b⟩ := h.budget
  apply b.central
  have g : p.hall.d ^ s 610 ≤ p.hall.d ^ s 603 :=
    pow_le_pow_of_le_one h.d_pos.le (h.d_small.trans (by norm_num)) (by eprice [])
  exact (hx.trans g).trans ((le_div_iff₀ (by norm_num)).mpr
    ((mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg h.d_pos.le _)).trans h.quiet))

private theorem apart {x} (hx : 0.03 ≤ p.hall.R x ∨ 1 ≤ |x 3|) :
    Recess p.hall x := by
  have e : ¬ (|p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1) := by
    rintro ⟨a, b, _⟩
    rcases hx with l | l
    · linarith only [l, le_trans (le_abs_self _) a]
    · exact (by norm_num : ¬ (1:K) ≤ 0.1) (l.trans b)
  refine ⟨le_of_not_gt fun g => e (h.main_tiny (g.le.trans ?_)),
    fun a => e (h.quiet_tiny a)⟩
  exact le_mul_of_one_le_left (pow_nonneg h.d_pos.le _) (by norm_num)

private theorem fence [AxK.Theory] : Fence p.hall Calendar.dw := by
  have R x : p.hall.R x = (srad x - 3) / p.hall.s := rfl
  have sp : 0 < p.hall.s := h.s_eq.symm ▸ h.mag.pos _
  have lo : Low (Wage.sp Calendar.dw) p.hall.s := h.s_eq.symm ▸ (h.mag.exactPrice _).low
  exact {
    pos := h.d_pos
    mass := h.m_eq.symm ▸ Calendar.stamp_mass.pos
    nonneg := Calendar.dw_nonneg
    main := fun hx => apart h (.inl hx)
    far := fun hx => apart h (.inr hx)
    radial := by intros; rw [R, R, srad_shiftT, srad_rot]
    disc := by
      intro x y hx g
      have q := rad_high g
      have b := lo.div (Price.ofNat (A := K) 100) (by norm_num)
      rw [sub_zero] at b
      have q := (abs_lt.mp ((q.abs_lt b).trans_eq
        (abs_of_pos (div_pos sp (by norm_num))))).1
      rw [R, le_div_iff₀ sp] at hx ⊢
      linarith only [hx, q]
    hood := by
      intro x y hx g
      refine apart h (.inr ?_)
      have b : |y 3 - x 3| < |(1:K)| := (g.apply 3).abs_lt ExactPrice.one.low
      rw [abs_one] at b
      linarith only [hx, (abs_lt.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans_lt b)).1]
    collar := by
      intro x hx
      have b : p.hall.d ^ s 270.8 ≤ (0.01:K) :=
        (pow_le_of_le_one h.d_pos.le (h.d_small.trans (by norm_num)) (by eprice [])).trans
          (h.d_small.trans (by norm_num))
      have e : 0.03 ≤ (x 2 - 3) / p.hall.s := by
        linarith only [(neg_le_abs _).trans (hx.1.trans b)]
      have pi : (2 : K) ≤ K.pi := by
        simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi
      have g : x ∈ polarDom :=
        ⟨by linarith only [(le_div_iff₀ sp).mp e, sp],
         (hx.2.trans b).trans_lt (by linarith only [pi])⟩
      rw [R, srad_polar g]
      exact e
  }

private theorem shelter [Warden.DriftTheory]
    [Warden.LowTheory] : Packet.Shelter p where
  healthy e v x := by
    obtain ⟨_, b⟩ := h.budget
    refine Wholesome.healthy (e.taut.wholesome b.err_tiny v x (b.wholesome x)) (by norm_num) ?_
    have t := (ExactPrice.real (show (1e-7 : ℝ) ≠ 0 by norm_num)).low
    norm_num [map_ofNat] at t ⊢
    exact t
  far := by
    obtain ⟨_, v⟩ := h.view
    exact ⟨_, fun x hx => v.firm.mink x (le_trans (by norm_num) hx)⟩

end

theorem provinceBank [Margin] [Rider] [Province.Trust] [AxK.Theory] [Warden.DriftTheory]
    [Warden.LowTheory] : ProvinceBank where
  shelter h := shelter h.depot
  fence h := fence h.depot

end Bank
end

/-! ## Issuing funds for solved cases -/

section
namespace Bank

open ZoomCalc Relay Silo Silo.Passport

/-- Funding stationary preparation (ADS `rell`). -/
theorem morningBank
    [Request] [Design] [Forecast] [Block] [Bell] [Aperture] [Vista] [T.Glide.Early]
    [Grain] [Peaks] [Facia] [Keel] [Loom] [Rider] [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]
    [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory] [Margin]
    [Forecast.Ready] [AirTheory] [T.Glide.Early.Safe] [D.Geo.Ward] [D.Geo.Warrant]
    [LampTheory] [DawnCordial] [Province.Trust] [DawnField] [CommonBank] [FirstCoin] :
    MorningBank := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  have dw : Calendar.dw = 1 := dawn_dw
  have age : (Calendar.slip 0).age = 0 := Dawn.age .main
  have ok : Province.dawn.OK := DawnCordial.ok
  have h := ok.depot
  have o : Opening Province.dawn.hall (Calendar.slip 0) := {
    toEarly := .of_patterns age Dawn.patterns
    toLamp := LampTheory.lamp ok age
    main := rfl
    dpos := h.d_pos
    price := by rw [h.d_eq, ← dw]; exact Calendar.stamp_scale.exactPrice
    setback := setback h }
  have wire : Nonempty (D.Geo.Wiring (vintage dawn)) := fresh_dawn.wiring
  constructor
  · intro k m
    have y := FirstCoin.cash m
    have e : morningPacket.brochure k .now = dawn := Office.brochure_one _ _
    have low : ¬ k.lower := by cases k <;> revert m <;> decide
    have startup : morningPacket.Prepay k 0 := {
      toOpening := o
      morning := m
      index := rfl
      solo := rfl
      wire := e.symm ▸ wire
      cheap := by rw [Packet.stipend, ite_eq_right low, dw, one_mul]
      contact := by rw [e]; exact fun _ => center h }
    exact (CommonBank.draw
      ⟨ok, y, DawnField.dawn.lease m y, fun _ => startup, fun _ => age⟩).1
  · intro a s ha
    obtain ⟨l⟩ := wire
    exact dark_dawn (b := dawn) (q := .full) o l (mem_inner.mpr ⟨ha, sector_inner.mp s⟩)
  · exact DawnField.dawn.agrees

end Bank
end

section
namespace Bank
open ZoomCalc Relay Silo Zones CapStage Station
open Harbor Stage Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
private theorem high [Zoom] [Grain] [AxK.Theory] :
    ∀ x, belt 0.385 x → hood (K.real Grain.p) 0.625 x → (2 : K) ≤ |x 3| := by
  have hp : K.real Grain.p ∈ Set.Ioc (0 : K) 0.1 := by
    constructor
    · simpa using K.real_strictMono Grain.pos
    · have q := K.real_strictMono.monotone (show Grain.p ≤ 0.1 from Grain.tiny.trans (by norm_num))
      norm_num [map_ofNat] at q ⊢
      exact q
  intro x a b
  exact le_trans (by norm_num) (polarAt_axis (σ:=0) hp ⟨a, b⟩)

variable [Bell] [AlmanacTables] [Morn] [Shed] [Aperture] [Vista] [Script]

open Desk Classical in
private theorem sunlight [SunTheory] [SunExtra] [Zoom] [Desk] [Desk.Compact] [Scenario]
    (hl : lane = .main) : Tall sun := by
  have d : Calendar.dw = scenario.dw := by
    change Calendar.dw = if Late then 0 else 1
    split
    · exact Calendar.dw_late (by assumption)
    · exact Calendar.dw_early (by assumption)
  have g := SunTheory.main hl
  rw [Tall, d]
  exact ⟨g.sharp, fun x hx v => SunExtra.extra hl v x hx, g.collar⟩

variable [Grain] [Peaks] [Facia] [Keel] [Loom] [Rider]
variable [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]
variable [CommonBank]

section

variable [Zoom] [Desk] [Calendar]
variable {p : Packet} {k : Case} {i : ℤ} {pr : Province} {τ : K → K → Prop}

omit [Morn] [Shed] [Script] in
private theorem renew (ok : pr.OK) (cas : k.Regular ∨ k = .white ∧ p.y.age = 0)
    (c : p.Cash k i pr τ) (l : p.Lifted) : p.Purse k i pr τ := by
  have h : ¬k.morning ∧ (k = .white → p.y.age = 0) := by
    rcases cas with ⟨e, w⟩ | ⟨rfl, a⟩
    · exact ⟨by simp [e], fun z => (w z).elim⟩
    · exact ⟨by decide, fun _ => a⟩
  exact (CommonBank.draw ⟨ok, c, l.lease c h.1, fun m => (h.1 m).elim, h.2⟩).1

end

variable [Cast] [RSky.Lamp] [Backdrop] [DawnStock] [Ell.KRespond]
variable [ProvinceBank] [Cordial] [SunTheory] [SunExtra]

theorem tomorrowBank [NomNext] [NewStock] [LastCoin] : TomorrowBank where
  purse hl _ hk :=
    let ok := Cordial.ok hl
    let l := tomorrow_lifted (ProvinceBank.fence ok) (sunlight hl)
    renew ok (.inl hk) (LastCoin.cash hl hk) l

variable [T.Glide.Early] [Warden.Archive] [AxK.Theory]
variable [NomNow] [NowTheory] [FrontTheory] [DawnField]

theorem stampBank [SingleCoin] : StampBank where
  purse hl _ hk :=
    let ok := Cordial.ok hl
    let l := single_lifted (ProvinceBank.fence ok) (sunlight hl) DawnField.dawn hl high
    renew ok (.inl hk) (SingleCoin.cash hl hk) l

theorem tripBank [NomNext] [PairCoin] [Ell.Respond] [DawnProgram] [BoxOffice]
    [Beacon] [Pairs.Registry] [Pen.Press] [Pen.Chief] [Matinee] :
    TripBank := by
  constructor
  intro z _ _ _ _ hl k hk
  have ok := Cordial.ok hl
  refine renew ok hk (PairCoin.cash hl hk)
    (double_lifted (ProvinceBank.fence ok) (sunlight hl) DawnField.dawn hl high ?_)
  intro age
  -- For this case at the first year the second, lower nomination
  -- needs improved polar widths. Here we can draw on the probes
  -- used for the initial stationary solve.
  have := Scenario.zoom (Calendar.today.early (age ▸ by decide))
  subst z
  intro x hx hh v a ha hd
  refine (BoxOffice.premiere hl age).warm.watches a ?_
  rw [Matinee.probe]
  refine .inl (.inl ⟨ha, ?_, ?_⟩)
  · have p := (ExactPrice.real Grain.pos.ne').low
    refine polarAt_disk (σ:=T.sZ) p ⟨hx, hh⟩ ?_
    exact (High.snd (hd zero_mem_delta)).mono (by eprice [])
  · intro t ht
    exact Frame.pace.fine (p := T.sVal) (by eprice []) (ExactPrice.mon _).low
      (by change s 275 + T.sVal ≤ Wage.basement; eprice [])
      (high_follow (high_rev (hd zero_mem_delta)) (hd ht))

end Bank
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Bank.provinceBank
  SmoothBranching.ADS.Ext.Room.Bank.dawnField
  SmoothBranching.ADS.Ext.Room.Bank.morningBank
  SmoothBranching.ADS.Ext.Room.Bank.tomorrowBank
  SmoothBranching.ADS.Ext.Room.Bank.stampBank
  SmoothBranching.ADS.Ext.Room.Bank.tripBank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
