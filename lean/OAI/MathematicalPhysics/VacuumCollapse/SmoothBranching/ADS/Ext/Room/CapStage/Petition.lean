module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Petitions for station staffing, recovery and edits

ADS `rell`, `rattach`. Buying recovery width, including plate and
tip clauses under aperture invoice tests.

* Dodge the tapers through a recovered station point. Transfer
  between *central* taper regions and the displaced ruling positions
  of placed waves.
* Reserve value up the ladder, escalating through rank changes.
* Certify the dockets, pay the station staff and build a program once
  there is room on all the required apertures.
* Pay for edits at and across years.
* A pointwise cold-wing criterion, to buy through a closed band all
  the way to the edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open Ultra ZoomCalc Radial Crew Station

open Marshal Counter Banks Relay Crown
variable [Request] [Design] [Forecast]

/-! ## Taper positions -/

section
variable [Zoom]

def Tapers (U : Set Point) (s : Stave K) : Prop :=
  ∀ e a, let w := s.wing e
    0 < w.chart.light a → 0 < w.shine a.1 → 0 < w.canvas a →
    w.canvas a < 2/5 → w.chart.pos a ∈ U

def Washed (s : Stave K) (x : Point) : Prop :=
  ∀ e z a, (s.wing e).hit z a = x → s.Face e z a → 2/5 ≤ (s.wing e).canvas a

def Clean (D : Docket) (x : Point) (j : Year.Rank) : Prop :=
  ∀ v, ∀ c ∈ D.cells .now, c.rank ≤ j → Washed (D.stave .now c v) x

omit [Request] [Design] [Forecast] in
theorem Tapers.washes {U s} (h : Tapers U s)
    {r g} (hr : Stave.Rich r g s)
    {q} (hq : q < r.pitch - 2 * r.b)
    {x} (avoid : ∀ y ∈ disc q x, y ∉ U) :
    Washed s x := by
  rintro e z a rfl hf
  by_contra! low
  have shine := lt_of_lt_of_le (a := 0) (by karith) hf.illum.shine
  have canvas := lt_of_lt_of_le (a := 0) (by karith) hf.illum.canvas
  have light : 0 < (s.wing e).chart.light a := ((hr.pen e).aperture.light canvas).symm ▸ zero_lt_one
  refine avoid _ ?_ (h e a light shine canvas low)
  change High _ (_ - _)
  rw [← neg_sub]
  exact ((hf.lamp hr).2.high hq).neg

omit [Zoom] in
theorem wage_pitch {y : Year} {t : Toll} {u} (ok : t.Valid y u)
    (c : Year.Cell) :
    y.crewWidth < y.pen c 20000 - 2 * t.charge := by
  have hw : 3 * y.crewWidth < y.pen c 20000 :=
    lt_of_lt_of_le (by eprice [y.pos]) (y.width_bounds _ _).1
  have ht : t.charge ≤ y.crewWidth := ok.charge_max.trans (by eprice [y.pos])
  karith [hw, ht]

def Trail (D : Docket) (U : Year.Rank → Set Point) : Prop :=
  ∀ v, ∀ c ∈ D.cells .now, Tapers (U c.rank) (D.stave .now c v)

theorem Trail.clean [Stave.Theory]
    {D : Docket} {U} (h : Trail D U)
    (ok : D.Valid) {air}
    (firm : (D.terrain D.scene).Firm D.m D.toll air)
    {x j} (avoid : ∀ k ≤ j, ∀ y ∈ disc D.y.crewWidth x, y ∉ U k) :
    Clean D x j := by
  intro v c hc lt
  exact (h v c hc).washes
    ((firm.soil (Cells.leaf hc)).stave () |>.rich (fun _ => v))
    (wage_pitch ok.toll c) (avoid _ lt)

end

theorem wages {d : Dial} (h : d.Armed) {i} (hi : i ≤ d.N) :
    d.width i ≤ d.y.crewWidth ∧ d.width i ≤ d.y.B0 := by
  have hw := ((keeper_range h).width i (by omega)).2
  exact ⟨hw, hw.trans (by eprice [d.y.pos])⟩

section
variable [Block] [Backdrop] [Silo.Vista]
theorem trail_at_dawn [Stave.Theory]
    {hall commit U pipe} {d : Banks.Dawn} (hd : Jetty.Bond hall commit U pipe d)
    {A} (t : d.Ticket A)
    {D : Docket} (hy : D.y = opening.y)
    (ok : D.Valid) {air} (firm : (D.terrain D.scene).Firm D.m D.toll air)
    (trail : Trail D U)
    {i} (hi : i ≤ opening.N) {x} (hx : x ∈ A.deep i) :
    Clean D x (opening.stage i) := by
  apply trail.clean ok firm
  rw [hy]
  intro k hk y hy' hh
  have inside := t.terrain.stable i hi _ hx (disc_anti (wages opening_armed hi).1 hy')
  exact t.outer i hi inside (hd.ends hk (opening.stage_le _) hh)

end

/-! ## Wage bounds -/

theorem recovery_cut {d : Dial} (h : d.Armed) (i) :
    d.ask i + 20 * d.gain ≤ d.y.crewCut := by
  have up : d.ask i ≤ d.goal + 4 * d.gain := min_le_right _ _
  have le : 2 * d.goal ≤ d.y.crewCut := by eprice [d.y.pos, h.goal_hi]
  karith [le, up, h.ordered, h.gain_start, d.gain_pos]

theorem opening_lambda [Block] [Forecast.Ready] :
    opening.goal + 10 * opening.gain ≤ 2 * s 800 := by
  dsimp [opening, openingYear, Dial.dawn, summit, Dial.gain, Year.f, Menu.ratio, Stage.Lane.startWt]
  rw [firstMenu_v, firstMenu_v, firstMenu_v]
  · price []
  all_goals decide +kernel

theorem crew_gain (y : Year) : 0 ≤ y.crewWin := by eprice [y.pos]

section
variable [Zoom] {d : Dial} {D : Docket}

/-- Staffing economy for width. -/
structure Slots (d : Dial) (D : Docket) : Prop where
  armed : d.Armed
  year : D.y = d.y
  charge : 10000 * D.toll.charge ≤ d.first

theorem Slots.band (h : Slots d D) {i} (hi : i ≤ d.N + 1) : D.Band (d.width i) := by
  refine ⟨h.charge.trans (d.first_le_width i), ?_⟩
  rw [Roster.top, h.year]
  exact (h.armed.width_hi hi).le.trans (by eprice [d.y.pos])

theorem Slots.next (h : Slots d D) (i) :
    d.width i + D.fee ≤ d.width (i+1) := by
  rw [Roster.fee, h.year, d.width_succ]
  exact add_le_add le_rfl (by eprice [d.y.pos])

end

section
variable [Block]

theorem slots_opening (y : Slip) (hy : y.year = openingYear)
    {k} (hk : k = Case.dawn ∨ k = Case.crisp) :
    10000 * (k.toll y).charge ≤ opening.first := by
  rw [opening, ← hy]
  rcases hk with rfl | rfl <;>
    change 10000 * (y.year.x * c 71) ≤ y.year.x * c 72 <;>
    eprice [y.year.pos]

omit [Block] in
theorem arrival_cut (y : Year) :
    100 * y.farPay ≤ y.crewCut := by
  eprice [y.pos]

section
open Ext.Stage Crown.Stage Radial.Stage Silo
variable [Script] [Bell] [AlmanacTables] [Zoom] [Desk] [Desk.Compact] [Scenario]
attribute [local instance] Scenario.calendar
open Calendar (slip)

theorem slots_renewal
    {k} (hk : k = Case.slate ∨ k = Case.white) :
    10000 * (k.toll (slip 0)).charge ≤ renewal.first := by
  suffices 10000 * (Case.slate.charge (slip 0)) ≤ renewal.first by
    rcases hk with rfl | rfl <;> exact this
  dsimp [Case.charge, renewal, Dial.renew]
  split <;> eprice []

/-- Two-year economy. In the first reading we erase the ahead slots
by their year rate. In the second reading we can buy ahead-year
earnings. -/
theorem erase_ahead (j : Year.Rank) :
    arrival ≤ (slip 1).year.cheap j / 2 := by
  dsimp [arrival, renewal, Dial.renew]
  eprice []

theorem return_cut : returnPay ≤ renewal.y.crewCut := by
  dsimp [returnPay, renewal, Dial.renew]
  eprice []

theorem advanced : renewal.y.B0 ≤ (slip 1).year.B0 := by
  dsimp [renewal, Dial.renew]
  eprice []

end

end

/-! ## Staffing an operator

Each docket we use has symmetries and is ready for ordinary tame use;
it has a price-eligible position. We'll also need an extra bed-width
condition. These credentials cover use of the docket with no ink.
-/

section
open Zones
variable [Zoom]

/-- For symmetry checks in stationary calculations it suffices to
use these generators. -/
def generators : Set Turn :=
  {h | h.O = 1 ∨ (h ∈ still ∧ h.time = 0 ∧ h.spectator = id)}

omit [Request] [Design] [Forecast] in
theorem generates {g : Sheet} : invariant still g ↔ invariant generators g := by
  constructor
  · intro H h hm
    exact H h (hm.elim Or.inl And.left)
  intro H h hm x
  let shift : Turn := { h with O := 1, orth := by simp, preserve := by simp }
  let rigid : Turn := { h with time := 0, spectator := id }
  have act : h.act x = shift.act (rigid.act x) := by
    simp [Turn.act, shift, rigid]
  rw [act, H shift (.inl rfl), H rigid (.inr ⟨hm,rfl,rfl⟩)]
  simp [shift, rigid]
structure Certified (D : Docket) : Prop where
  ready : D.Ready
  bedside : D.Bedside
  rotary : D.Rotary 0 generators
  alpha : UniformZ D.toll.charge D.alpha
  wall : UniformZ D.toll.charge D.wall

/-- A motion regime supported by a docket. -/
def Fair (D : Docket) (w : Weather) : Prop :=
  D.Windy w ∧ ∀ a ∈ w.probes 0, ∀ t ∈ delta, D.alpha (a t) = 1

/-- Can afford this aperture at the indicated widths. -/
def CanPay (D : Docket) (P : ℕ → Roger) : Prop :=
  ∀ i, ∃ w, Fair D w ∧ w.probes 0 ⊆ P i ∧ P (i+1) ⊆ w.probes D.travel

namespace Certified
variable {D : Docket} (c : Certified D)
include c

theorem empty : CanPay D (fun _ => ∅) :=
  fun _ => ⟨.empty, ⟨c.ready.empty, fun _ ha => ha.elim⟩, Set.empty_subset _, Set.empty_subset _⟩

variable [Pen.Press] [Pen.Chief]

section
variable [Marshal.Theory] [Crew.Theory]

theorem strong : (D.office 0).Strong := c.ready.strong c.bedside (.zero _)

theorem spin : (D.office 0).Spin still := by
  intro g hg symm
  exact generates.mpr (c.ready.spin c.bedside (.zero _) c.rotary hg (generates.mp symm))

theorem salary {P} (fair : CanPay D P) {d} (s : Slots d D) : Salary (D.office 0) d P := by
  intro i hi
  obtain ⟨w, ⟨weather,one⟩, small,large⟩ := fair i
  have band := s.band (show i ≤ d.N + 1 by omega)
  have fee : D.toll.charge ≤ d.width i :=
    by karith [band.1, ((keeper_range s.armed).width i (by omega)).1]
  intro g hg width on
  obtain ⟨u,h⟩ := c.ready.feels c.bedside (.zero _) band
    (c.alpha.mono' fee) (c.wall.mono' fee) (.zero _ _) weather
    (.zero _ _) (fun a ha => .inl (one a ha)) hg width
    (fun a ha => on a (small ha))
  exact ⟨u.mono' (s.next i), fun a ha => h a (large ha)⟩

end

variable [CouponTheory]

theorem cheap {U v} (wide : Avg.Wide D.top U)
    (h : ∀ s, ∀ a ∈ D.cells s, Expired (D.stave s a v) U)
    {g} (hg : (D.office 0).Standing g) {x} (hx : x ∈ U) :
    Price D.y.crewCut ((D.office 0).load g (v,x)) := by
  have u := c.ready.cheap (.zero _) le_rfl wide
    (fun s a ha => Or.inl (h s a ha)) (c.bedside.patch hg)
  rw [D.load_eq]
  exact u.load x hx

theorem free {v x q} (cut : q ≤ D.y.crewCut)
    (wash : ∀ s, ∀ a ∈ D.cells s,
      (∀ y ∈ disc D.top x, Washed (D.stave s a v) y) ∨
      q ≤ (D.year s).cheap a.rank / 2)
    (alpha : ∀ y ∈ disc D.top x, D.alpha (v,y) = 1) :
    (D.office 0).FreeAt v x q := by
  refine c.ready.free c.bedside (.zero _) cut (fun s a ha => ?_) alpha
  rcases wash s a ha with clean | pay
  · exact pristine_blank clean rfl q
  · exact Or.inr (Or.inl (show q ≤ 0.99 * (D.year s).cheap a.rank by
      have pos : 0 ≤ (D.year s).cheap a.rank := by eprice [(D.year s).pos]
      karith [pay,pos]))
end Certified
end

section
variable [Zoom]

/-- Outer apron used to erase panels (including the thicker strip
on the inner side of the annulus). -/
def fringe : Set Point := {x | ¬ belt 0.1 x}

section
open AxK Zones
omit [Request] [Design] [Forecast]

theorem fringe_wide [AxK.Theory] {w : ℝ} (hw : 0 ≤ w) : Avg.Wide w fringe := by
  intro x hx y hy low
  exact hx (low.high (show High 0 (x-y) by simpa using (High.mono hy hw).neg))

theorem outside_fringe {x} (hx : x ∉ fringe) : x ∈ Station.shell 0.11 := by
  have b : belt 0.1 x := of_not_not hx
  exact (b 0.11 (by karith)).trans (by norm_num [map_ofNat])

theorem wick_fringe {x} (hx : srad x ≤ 2.881) : x ∈ fringe := by
  by_contra h
  karith [hx, abs_le.mp (outside_fringe h)]

theorem fringe_exterior {x} (hx : x ∈ fringe) : 0.1 ≤ |srad x - 3| := by
  by_contra! h
  exact hx (capped.of_le (h.le.trans (by norm_num [map_ofNat])))

end

/-- Expired panels through this region. -/
def Desolate (D : Docket) : Prop :=
  ∀ v s, ∀ a ∈ D.cells s, Expired (D.stave s a v) fringe

end

/-! ## Station recovery and aperture staffing -/

variable [Pen.Press] [Pen.Chief]

def Recoverable [Zoom] (D : Docket) (d : Dial) (A : Arena) : Prop :=
  ∀ i ≤ d.N, ∀ x ∈ A.deep i, (D.office 0).FreeAt 0 x (d.ask i + 20 * d.gain)

section
variable [Block] [Backdrop] [Silo.Vista]

theorem recover_at_dawn [CouponTheory] [Stave.Theory]
    {D : Docket} (c : Certified D) (hy : D.y = opening.y)
    {hall commit taper pipe} {d : Banks.Dawn} (bank : Jetty.Bond hall commit taper pipe d)
    {A} (t : d.Ticket A)
    (trail : Trail D taper)
    (slots : ∀ s, ∀ a ∈ D.cells s, s = .now ∧ a.rank ≤ 9)
    (alpha : ∀ x, D.alpha x = 1) :
    Recoverable D opening A := by
  intro i hi x hx
  refine c.free (hy.symm ▸ recovery_cut opening_armed i) ?_ (fun _ _ => alpha _)
  intro s a ha
  obtain ⟨rfl,cheap⟩ := slots s a ha
  rcases le_or_gt a.rank (opening.stage i) with past | later
  · left
    intro y hy'
    have byWidth : (opening.width i ≤ D.y.B0) := hy.symm ▸ (wages opening_armed hi).2
    exact trail_at_dawn bank t hy c.ready.toValid c.ready.firm trail hi
      (t.terrain.stable i hi _ hx (disc_anti byWidth hy')) 0 a ha past
  · right
    change _ ≤ D.y.cheap _ / 2
    rw [hy]
    exact (cheap_after_rung i cheap later).le

end

section
variable [Zoom]

theorem recover_on_bands [CouponTheory]
    {D : Docket} (c : Certified D)
    {d : Dial} (armed : d.Armed) (hy : D.y = d.y)
    {A : Arena} {U} (outer : ∀ i ≤ d.N, A.deep i ⊆ U)
    (wide : Avg.Wide D.top U)
    (clean : ∀ s, ∀ a ∈ D.cells s, ∀ x ∈ U, Washed (D.stave s a 0) x)
    (alpha : ∀ x ∈ U, D.alpha (0,x) = 1) :
    Recoverable D d A := by
  intro i hi x hx
  have inc := wide x (outer i hi hx)
  exact c.free (hy.symm ▸ recovery_cut armed i)
    (fun s a ha => Or.inl fun _ hx => clean s a ha _ (inc hx))
    (fun _ hx => alpha _ (inc hx))

omit [Pen.Press] [Pen.Chief] in
theorem fringe_top [AxK.Theory] (D : Docket) : Avg.Wide D.top fringe :=
  fringe_wide (show 0 ≤ D.y.B0 by eprice [D.y.pos])

theorem wick_cheap [AxK.Theory] [CouponTheory] {d : Dial} (armed : d.Armed)
    {D : Docket} (c : Certified D) (hy : D.y = d.y) (gone : Desolate D) :
    (D.office 0).Cheap {x | AxK.srad x.2 ≤ 2.881} d.goal :=
  fun _ hg _ hx =>
    (c.cheap (fringe_top D) (gone _) hg (wick_fringe hx)).mono (hy.symm ▸ through_crew armed)

def keeper (D E : Docket) (ψ : Point → K) : Keeper :=
  ⟨D.office 0, E.office 0, ψ⟩

/-- A station comparison, for all spectator values. -/
def Matched (D E : Docket) (U : Set Point) (p : ℝ) : Prop :=
  ∀ v, (D.office 0).Cross (E.office 0) v v U p D.y.crewWin

variable {D E : Docket}

theorem Certified.matched {U p} (c : Certified D) (c' : Certified E)
    (patch : ∀ v, D.PatchMatch E v v U)
    (bridges : ∀ v, D.Bridges E 0 0 v v U p) :
    Matched D E U p :=
  fun v => (bridges v).cross c.bedside c'.bedside (patch v)

theorem matched_empty (D E : Docket) (p : ℝ) : Matched D E ∅ p :=
  fun _ _ _ _ _ _ _ _ hx => hx.elim

theorem Matched.same {U p} (m : Matched D E U p) {g}
    (hg : (D.office 0).Standing g) (hg' : (E.office 0).Standing g)
    {x} (hx : x ∈ U) (v) :
    Price p ((D.office 0).load g (v,x) - (E.office 0).load g (v,x)) := by
  have h := m v (p := p-D.y.crewWin) hg hg'
    (fun _ _ => by rw [sub_self]; exact Price.zero) x hx
  rwa [sub_add_cancel, min_self] at h
variable [Crew.Theory] [KeeperTheory] [Marshal.Theory] [CouponTheory] [AxK.Theory]

theorem hire
    (c : Certified D) (c' : Certified E)
    {d} (pay : Slots d D) (pay' : Slots d E)
    {seed} (pivot : D.pivot = static seed) (pivot' : E.pivot = static seed)
    {lam} (lam_val : Price (d.goal + 10 * d.gain) (lam - D.lam))
    (gone : Desolate D) {A} (recovers : Recoverable D d A)
    {Q ψ w} (foyer : Foyer A.probe Q ψ w) (width : w ≤ d.first)
    (base : CanPay D Q) (sharp : CanPay E A.probe)
    {U} (mask : Function.support ψ ⊆ U) (m : Matched D E U D.y.crewCut) :
    (keeper D E ψ).Hired d A seed lam where
  range := keeper_range pay.armed
  base := c.strong
  sharp := c'.strong.toOK
  base_spin := c.spin
  sharp_spin := c'.spin
  base_year := pay.year
  sharp_year := pay'.year
  base_pivot := pivot
  sharp_pivot := pivot'
  lambda := lam_val
  tests := foyer.tests width (c.salary base pay) (c'.salary sharp pay')
  recovers i hi x hx := recovers i hi x hx.1
  erases := by
    rw [← pay.year]
    intro g hg x hx
    refine c.cheap (fringe_top D) (gone _) hg ?_
    by_contra h
    exact hx (le_trans (outside_fringe h) (by karith : (0.11 : K) ≤ 0.299))
  compare := by
    rw [← pay.year]
    exact fun _ hg hg' _ hx => m.same hg hg' (mask hx) 0

end

/-! ## Payment paths at dawn -/

section
omit [Pen.Press] [Pen.Chief]
open Zones
variable [Block]

def calm (z : Hush) (i : ℕ) : Weather := z.series (fee i) (Wage.step openingYear)

def allDay (b : Band) (z : Hush) (i : ℕ) : Weather :=
  Weather.union
    (Weather.union ⟨fun _ => (polar b.p).probes⟩ ⟨fun _ => (upper b).probes⟩)
    (calm z i)

variable {D : Docket}

theorem travel (hy : D.y = openingYear) (i : ℕ) :
    fee i + D.travel * Wage.step openingYear ≤ fee (i+1) := by
  rw [Roster.travel, hy, fee, fee, Nat.cast_add i, Nat.cast_one, add_mul, ← add_assoc]
  exact add_le_add le_rfl (by eprice [openingYear.pos])

theorem calm_zero (z : Hush) (i : ℕ) :
    (calm z i).probes 0 = z.quiet (fee i) := by
  simp [calm, Hush.series]

theorem canPay_calm {z} (hy : D.y = openingYear) (h : ∀ i, Fair D (calm z i)) :
    CanPay D (fun i => z.quiet (fee i)) :=
  fun i => ⟨calm z i, h i, (calm_zero _ i).subset, z.quiet_anti (travel hy i)⟩

theorem canPay_allDay {b z} (hy : D.y = openingYear) (h : ∀ i, Fair D (allDay b z i)) :
    CanPay D (WD b z) :=
  fun i => ⟨allDay b z i, h i,
    Set.union_subset_union (Set.Subset.refl _) (calm_zero _ i).subset,
    Set.union_subset_union (Set.Subset.refl _) (z.quiet_anti (travel hy i))⟩

end

/-! ## Completing the booking -/

/-- Staffing a dossier, with Width and Pace claims. -/
structure Posting [Zoom] (D : Docket) (d : Dial) (seed : MetricSlice K) (P : ℕ → Roger) :
    Prop where
  certified : Certified D
  slots : Slots d D
  pivot : D.pivot = static seed
  canPay : CanPay D P

section
open Zones Silo Ext.Stage Crown.Stage Radial.Stage Ell
variable [Block] [Backdrop] [Vista]

omit [Pen.Press] [Pen.Chief] [Backdrop] [Vista] in
theorem cost_le_dawn [Forecast.Ready] : Band.cost ≤ opening.first := by
  dsimp [Band.cost, opening, Dial.dawn, openingYear, Stage.Lane.startWt]
  price []

section
variable [Forecast.Ready] [Crew.Theory] [KeeperTheory] [Marshal.Theory] [CouponTheory]
  [AxK.Theory] [Stave.Theory] [Banks.Theory]

theorem prepare_dawn [MantelTheory] [Zones.SlideTheory]
    {D E : Docket} {b : Band} (ok : b.OK) {z : Hush}
    (base : Posting D opening dawnVenueK (fun i => z.quiet (fee i)))
    (sharp : Posting E opening dawnVenueK (WD b z))
    (lam_val : Price (2 * s 800) D.lam)
    (alpha : ∀ x, D.alpha x = 1)
    (slots : ∀ s, ∀ a ∈ D.cells s, s = .now ∧ a.rank ≤ 9)
    (m : Matched D E (loft b) D.y.crewCut)
    (gone : Desolate D)
    {d : Banks.Dawn} {hall face taper pipe} (bank : Jetty.Bond hall face taper pipe d)
    (enter : (upper b).region ⊆ face 9)
    (buried : Disjoint z.away (Canals.hull d.B))
    (trail : Trail D taper)
    (cross : Crosses b z dawnGroundK.h pipe)
    (watches : Watches (WD b z 0) dawnGroundK dawnGroundK.S)
    {value J} (wager : Wager (WD b z 0) d pipe value J) :
    ∃ ψ, MatineeTerms (keeper D E ψ) (d.arena (WD b z)) ⟨value,J,pipe.ribbon⟩ face := by
  obtain ⟨ψ,mask⟩ := MantelTheory.mantel ok
  have foyer := cross.ok.foyer mask.toMask (fun _ => mantel_one mask)
  have cost : Price (opening.goal + 10 * opening.gain) (0 - D.lam) := by
    rw [zero_sub]; exact lam_val.neg.mono opening_lambda
  have ticket := Banks.at_dawn (cross.ok.sound bank enter buried)
  have recovers := recover_at_dawn base.certified base.slots.year bank ticket trail slots alpha
  refine ⟨ψ,
    { hired := hire base.certified sharp.certified base.slots sharp.slots base.pivot sharp.pivot
        cost gone recovers foyer cost_le_dawn base.canPay sharp.canPay (mantel_support mask) m
      terrain := ticket.terrain
      reserved := reserve wager ticket (Banks.at_pipe cross.pipe)
        (stripe_exit cross.pipe bank.exit) (fun i _ => cross.track i)
      watches := watches
      admit := fun i hi _ hx => ticket.inner i hi (bank.clear (opening.stage_le _) hx)
      fresh := ?_ }⟩
  intro x hx
  have h := ticket.outer 0 (Nat.zero_le _) hx
  rw [show opening.stage 0 = 0 from Dial.dawn_stage_zero _] at h
  exact shadow_zero (fun h' => h (bank.starts h'))

end

variable [Script] [Cast] [DawnStock] [Bell] [AlmanacTables] [KRespond] [Aperture]
attribute [local instance] Scenario.calendar
open Stage.Scenario

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Motion criterion for a returning dossier (first few years are
in the original zoom; after that no chamber is used). -/
structure Cue (D : Docket) (X : ℝ → Set (KV 4)) (P : Roger) : Prop where
  late : Desk.Late → P = ∅
  watches : Watches P ground film.twin
  sharp : ∃ E U ψ w, Posting E renewal twinMist (fun _ => P) ∧
    Foyer (fun _ => P) (fun _ => ∅) ψ w ∧ w ≤ renewal.first ∧
    Function.support ψ ⊆ U ∧ Matched D E U D.y.crewCut
  sound : Jetty.BandBond X → ∃ S, (Jetty.bands X S).Sound (fun _ => P)

theorem empty_cue {D : Docket} {X}
    (base : Posting D renewal twinMist (fun _ => ∅)) : Cue D X ∅ where
  late _ := rfl
  watches := ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  sharp := ⟨_,_,_,_, base, empty_foyer _, le_rfl, fun _ h => False.elim (h rfl),
    matched_empty D D _⟩
  sound := empty_bands

/-- Offer for a specific returning program. We can test this
before setting the programmer; upon the choice this gives
`Station.ReturnBooking`. -/
def Offer (D : Docket) (X : ℝ → Set (KV 4)) (P : Roger)
    (prog : Station.Program) : Prop :=
  ∃ k : Keeper, ∃ A : Arena,
    ReturnTerms k A (X 8) (X 7.8) ∧
    k.base = D.office 0 ∧ (∀ i, A.probe i = P) ∧
    prog = ⟨A,k.load,.blank renewal.goal⟩

variable {D : Docket} {X : ℝ → Set (KV 4)} {P : Roger}

theorem Offer.booking [KeeperTheory] [Programmer] [Respond]
    (offer : Offer D X P Programmer.program)
    (start : Admission) {E : Docket}
    (station : Stationed (E.office 0) (X 8) 0.35 (tankWidth (Calendar.slip 0)) arrival P twinMist)
    (hl : D.lam = E.lam) (m : Matched D E Set.univ arrival) :
    ReturnBooking := by
  obtain ⟨_, _, terms, base, probes, eqn⟩ := offer
  refine terms.booking eqn (a := E.office 0) ?_ start
  exact
    { arrives := by rw [probes]; exact station
      lam := by rw [base]; exact hl
      crosses := ⟨D.y.crewWin, arrival, le_rfl, by rw [base]; exact m 0⟩ }

theorem Offer.earned [KeeperTheory] [Programmer] [Respond] [NewStock] [Screening]
    (offer : Offer D X P Programmer.program) (hl : lane = .main) :
    Stationed (D.office 0) (X 7.8) 0.36 (2 * renewal.first) renewal.goal P newMist := by
  obtain ⟨_, _, terms, base, probes, eqn⟩ := offer
  have sess := Screening.session hl; rw [eqn] at sess
  simpa [base, probes] using terms.earnings sess

variable [Crew.Theory] [KeeperTheory] [Marshal.Theory] [CouponTheory]
  [AxK.Theory] [Banks.Theory]

theorem prepare_return
    (base : Posting D renewal twinMist (fun _ => ∅))
    (hl : hall.lam = D.lam)
    (gone : Desolate D)
    (server : Jetty.BandBond X)
    (wick : ∀ x, AxK.srad x ≤ 2.881 → x ∈ X 7.8)
    (wide : Avg.Wide D.top (X 8))
    (clean : ∀ s, ∀ a ∈ D.cells s, ∀ x ∈ X 8, Washed (D.stave s a 0) x)
    (alpha : ∀ x ∈ X 8, D.alpha (0,x) = 1)
    (cue : Cue D X P) :
    ∃ prog, Offer D X P prog := by
  obtain ⟨E,_,ψ,_,sharp,foyer,width,mask,m⟩ := cue.sharp
  obtain ⟨S, sound⟩ := cue.sound server
  have t := Banks.on_bands sound
  have recovers := recover_on_bands base.certified renewal_armed base.slots.year t.outer
    wide clean alpha
  exact ⟨_, keeper D E ψ, (Jetty.bands X S).arena (fun _ => P),
    { hired := hire base.certified sharp.certified base.slots sharp.slots base.pivot sharp.pivot
        (by rw [hl, sub_self]; exact Price.zero) gone recovers foyer width
        base.canPay sharp.canPay mask m
      terrain := t.terrain
      noneLate := cue.late
      watches := cue.watches
      readDeep := t.outer 0 (Nat.zero_le _)
      writeDeep := t.inner _ le_rfl
      wick := fun x _ => wick x
      cheap := wick_cheap renewal_armed base.certified base.slots.year gone },
    rfl, fun _ => rfl, rfl⟩

end

section
variable [Desk] [Desk.Compact] [Scenario] [Hand]
  [MantelTheory] [Zones.SlideTheory]

theorem lower_cue {D E : Docket} {b : Band} (ok : b.OK)
    (early : ¬ Desk.Late)
    {U} (chamber : (lower T.sZ b.p U).OK ground.h)
    {X : ℝ → Set (KV 4)} (keeps : (lower T.sZ b.p U).region ⊆ X 7.8)
    (watches : Watches (lower T.sZ b.p U).probes ground film.twin)
    (sharp : Posting E renewal twinMist (fun _ => (lower T.sZ b.p U).probes))
    (cost : Band.cost ≤ renewal.first)
    (m : Matched D E (floorCap b.p) D.y.crewCut) :
    Cue D X (lower T.sZ b.p U).probes where
  late h := (early h).elim
  watches := watches
  sharp := by
    obtain ⟨_,h⟩ := MantelTheory.hood ok
    exact ⟨E, _, _, _, sharp, chamber_foyer chamber h.toMask
      (fun _ => hood_one h), cost, hood_support h, m⟩
  sound h := chamber_bands chamber h keeps

end

end

/-! ## Comparisons of operator calls

Here are four elementary edits that pay off in each year:
through a dawn chamber, through a lower chamber, attaching a
year, and keeping the future year. They only need the zone
credentials, namely width, panel stability for kept waves and
expiration for certain omitted waves.

The first transfer from dawn into through-wall evolution is
more involved (there the waves can also be recut).
-/

section
variable [Zoom] [CouponTheory]

theorem Certified.edit {D E : Docket} (c : Certified D) (c' : Certified E)
    (peers : D.Peers E)
    (cells : E.cells ≤ D.cells)
    (panel : ∀ v s, ∀ a ∈ E.cells s, D.panel 0 v s a = E.panel 0 v s a)
    (alpha : D.alpha = E.alpha) (wall : D.wall = E.wall)
    {U} (wide : Avg.Wide D.top U)
    (stable : ∀ v s, ∀ a ∈ E.cells s, (D.snap v s a).Stable U)
    {p} (cut : p ≤ D.y.crewCut)
    (omitCell : ∀ v s, ∀ a ∈ D.cells s, a ∉ E.cells s → Omittable (D.panel 0 v s a) U p) :
    Matched D E U p := by
  refine c.matched c' (fun _ _ _ => ⟨by rw [alpha], Or.inr (by rw [wall])⟩) ?_
  intro v
  exact c.ready.edit c'.ready (.zero _) (.zero _) cut
    { peers := peers
      wide := wide
      left := cells
      right := le_refl _
      stable := stable v
      identical := fun s a h => by rw [panel v s a h]; exact .refl _
      erase := omitCell v
      erase' := fun _ _ h h' => (h' h).elim }

end

variable [Block] [Press] [T.Disk.Engine] [D.Geo.Widget] [Inset]

section
variable [Zoom]

omit [Pen.Press] [Pen.Chief] in
theorem selection_iff {p : Packet} {k : Case} {s a} :
    a ∈ (p.docket k).cells s ↔ a ∈ k.cells ∧ (s = .ahead → p.pair) := by
  change _ ∈ k.selection p.pair s ↔ _
  cases s <;> cases p.pair <;> simp [Case.selection]

omit [Pen.Press] [Pen.Chief] in
private theorem panel_eq {p p' : Packet} {k k' s s' v a}
    (hy : (p.roster k).year s = (p'.roster k').year s')
    (hb : p.brochure k s = p'.brochure k' s')
    (hq : k.survey = k'.survey) :
    (p.docket k).panel 0 v s a = (p'.docket k').panel 0 v s' a := by
  refine Invoice.Panel.ext hy rfl ?_ rfl
  change ({ leaflet := (p.brochure k s).slip.leaflet
            lobby := (p.brochure k s).lobby k.survey v } : Crown.Stage K) = _
  rw [hb,hq]; rfl
variable [CouponTheory]

theorem sharpen (p : Packet) {k l : Case} {j : Year.Rank}
    (cases : (k = .dawn ∧ l = .crisp ∧ j = 6) ∨ (k = .slate ∧ l = .white ∧ j = 8))
    (c : Certified (p.docket k)) (c' : Certified (p.docket l))
    {U} (wide : Avg.Wide (p.docket k).top U)
    (stable : ∀ v, (p.docket k).Stable v U)
    (exp : ∀ v s, ∀ a ∈ (p.docket k).cells s, a.rank < j → Expired ((p.docket k).stave s a v) U) :
    Matched (p.docket k) (p.docket l) U p.y.year.crewCut := by
  have cells (s a) : a ∈ (p.docket l).cells s ↔ a ∈ (p.docket k).cells s ∧ j ≤ a.rank := by
    rw [selection_iff, selection_iff, Case.mem_cells, Case.mem_cells]
    rw [show l.survey = k.survey by rcases cases with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> rfl]
    rw [show (l.hasRank a.rank = true) = (k.hasRank a.rank ∧ j ≤ a.rank) by
      apply propext
      rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [Case.hasRank]
      · exact and_comm
      · exact ⟨fun h => by rw [h]; decide, fun h => le_antisymm h.1.2 h.2⟩]
    simp only [and_assoc,and_left_comm,and_comm]
  have sub : (p.docket l).cells ≤ (p.docket k).cells :=
    fun s a ha => ((cells s a).mp ha).1
  refine c.edit c' ⟨rfl, fun _ _ => rfl, rfl⟩ sub ?_ ?_ rfl wide
    (fun v s a ha => stable v s a (sub s ha)) le_rfl ?_
  · intro v s a _
    refine panel_eq rfl ?_ ?_ <;>
      rcases cases with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> rfl
  · rcases cases with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> rfl
  · exact fun v s a h h' =>
      Or.inl (exp v s a h (lt_of_not_ge fun le => h' ((cells s a).mpr ⟨h, le⟩)))

end

section
open Ext.Stage Crown.Stage Radial.Stage Silo Ell Stage.Scenario

variable [Bell] [Aperture] [Vista] [T.Glide.Early]
  [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
  [Backdrop] [DawnStock] [KRespond] [Script] [Cast]
  [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] [NomNow] [NomNext]

abbrev now := singlePacket.docket .slate
abbrev both := doublePacket.docket .slate
abbrev aheadOnly [NewStock] := tomorrowPacket.docket .slate

attribute [local instance] Scenario.calendar
variable [CouponTheory]

theorem attaches (c : Certified both) (c' : Certified now) :
    Matched both now Set.univ arrival := by
  have no (a) : a ∉ now.cells .ahead := fun h =>
    show False from Bool.false_ne_true ((selection_iff.mp h).2 rfl)
  refine c.edit c' ⟨rfl, ?_, rfl⟩ ?_ ?_ rfl rfl (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (arrival_cut renewal.y) ?_
  · exact fun _ h => (Bool.false_ne_true h).elim
  · intro s a h; cases s with
    | now => exact h
    | ahead => exact (no _ h).elim
  · intro v s a h; cases s with
    | now => rfl
    | ahead => exact (no _ h).elim
  · intro _ s a h miss
    cases s with
    | now => exact (miss h).elim
    | ahead =>
      refine Or.inr (Or.inl ?_)
      have cheap := erase_ahead a.rank
      change arrival ≤ 0.99 * (Calendar.slip 1).year.cheap a.rank
      have pos : 0 ≤ arrival := by dsimp [arrival,renewal,Dial.renew]; eprice []
      karith [cheap,pos]

omit [Pen.Press] [Pen.Chief] [Press] [T.Disk.Engine] [D.Geo.Widget] [Inset] [CouponTheory] in
theorem ahead_brochure [NewStock] :
    doublePacket.brochure .slate .ahead = tomorrowPacket.brochure .slate .now := by
  change nextOffice.brochure .slate = (nextOffice.pin 0).brochure .slate
  exact general nextOffice (fun _ => rfl)
where
  general (o : Office) (same : ∀ v, o.loLedger v = o.loLedger 0) :
      o.brochure .slate = (o.pin 0).brochure .slate := by
    rw [o.brochure_lo rfl, (o.pin 0).brochure_lo rfl]
    exact congrArg (Silo.Brochure.mk o.toTicket) (funext same)
theorem forwards [NewStock] (c : Certified both) (c' : Certified aheadOnly)
    {U} (wide : Avg.Wide both.top U)
    (stable : ∀ v, both.Stable v U)
    (exp : ∀ v, ∀ a ∈ both.cells .now, Expired (both.stave .now a v) U) :
    Matched both aheadOnly U returnPay := by
  refine c.matched c' (fun _ _ _ => ⟨rfl,Or.inr rfl⟩) (fun v =>
    c.ready.advance c'.ready (.zero _) (.zero _) return_cut ?_)
  exact
    { future := rfl
      solo := rfl
      lam := rfl
      wide := fun _ hx _ hy => wide _ hx (disc_anti advanced hy)
      cells := rfl
      stable := stable v .ahead
      identical a _ := by
        have same : both.panel 0 v .ahead a = aheadOnly.panel 0 v .now a :=
          panel_eq rfl ahead_brochure rfl
        rw [same]; exact .refl _
      platform := ⟨_, .rfl, wide, stable v .ahead, fun a ha => Or.inl (exp v a ha)⟩ }

end

end

open Ultra ZoomCalc Radial Crew Station Marshal

/-! ## Fee through a cold point

Absence of even the central light **at one point** will suffice
to put the wing out of play in a whole halo. This lets us work
to the endpoint of closed bands.
-/

variable [Zoom]

theorem lamp_iff {w : Wing K} (c : w.chart.Legal) (x) :
    D.Geo.Lamp w x ↔ 0 < w.chart.pad x := by
  constructor
  · rintro ⟨a,light,rfl⟩
    rwa [c.pad_at light]
  · intro hp
    obtain ⟨j,hj⟩ : ∃ j, 0 < w.chart.share j x := by
      by_contra! h
      exact not_le_of_gt zero_lt_one
        ((c.sum_share hp).symm.le.trans (Finset.sum_nonpos fun j _ => h j))
    exact ⟨_, by rwa [c.light_back hp hj], c.pos_back hp hj⟩

theorem expired_disc [ArcTheory] {s : Stave K} {r g} (rich : Stave.Rich r g s)
    {p} (h : r.b ≤ p) {x} (cold : ∀ e, (s.wing e).chart.pad x ≤ 0) :
    Expired s (disc p x) := by
  intro e z a face at_disc
  have wp := rich.pen e
  have canvas := lt_of_lt_of_le (a := 0) (by karith) face.illum.canvas
  have hx := le_antisymm (cold e) (wp.chart.pad x).1
  have lit := wp.canvas_pad canvas z
  have far := wp.smooth.chart_pad.high_sub (p := 0)
    (fun y => Price.one.of_le (wp.chart.pad y).1 (wp.chart.pad y).2) at_disc
  rw [hx, sub_zero] at far
  have no := (far.mono (show (0:ℝ) ≤ 0+p-r.b by karith [h])).sub lit
  rw [sub_sub_cancel] at no
  exact (ExactPrice.one (A := K)).low no

variable [Request] [Design] [Forecast]

open Crown

def DarkPoint (d : Docket) (v : K) (x : Point) : Prop :=
  ∀ s, ∀ a ∈ d.cells s, ∀ e, ¬ D.Geo.Lamp ((d.stave s a v).wing e) x

theorem dark_disc [ArcTheory] [Stave.Theory]
    {d : Docket} (ready : d.Ready) {v x} (dark : DarkPoint d v x) :
    ∀ s, ∀ a ∈ d.cells s, Expired (d.stave s a v) (disc d.top x) := by
  intro s a ha
  have rich := (ready.firm.soil (Cells.leaf ha)).stave () |>.rich (fun _ => v)
  apply expired_disc rich
  · exact ready.toValid.toll.charge_max.trans (show _ ≤ d.y.B0 by eprice [d.y.pos])
  · exact fun e => le_of_not_gt fun gt =>
      dark s a ha e ((lamp_iff (rich.pen e).chart x).mpr gt)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage
