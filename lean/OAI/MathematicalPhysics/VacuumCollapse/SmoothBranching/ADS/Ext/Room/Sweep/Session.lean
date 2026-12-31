module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankCharter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Packet.BankFlag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangePalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomPalaceStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Facts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Costs and operator comparisons during renewal

Proof core for activating a renewal sweep once we've established
the relevant geometry and analytic estimates. We first give lemmas,
then (second part) work at the booths (per panel and case), collect
into a fair, and arrive at the sweep contracts, still assuming the
directions wind-sensitive to the booths are admissible, styles of
the inputs, and the initial credit.

Lemmas for activating the sweep API:

* edit docket billings in one or two years;
* move between billings (go forward a year by first adding a year
  then retiring one);
* convert licenses, sharp-weather coverage etc. to conditions on
  the effective agencies;
* check zone widths, masks and rendering via one-year score controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

open Crown (Stand)
open Marshal

variable [Request] [Design] [Forecast]

section

/-! ## Price comparisons -/

abbrev gap (y : Year) : ℝ := 20 * y.farPay

theorem win_pos (y : Year) : 0 < y.crewWin := by eprice [y.pos]

theorem gap_le (y : Year) : gap y ≤ y.crewCut := by eprice [y.pos]

/-- Second year's charges are superfluous when checking overlap
at first-year price. And second-year price is within first-year
range of recovery. -/
theorem leap_cost {y z : Year} (hn : y.menu.Next z.menu) (hx : z.x = y.f) :
    (∀ j, gap y ≤ 0.99 * z.cheap j) ∧ gap z ≤ y.crewCut := by
  constructor
  · intro j
    calc
      _ ≤ y.f * y.menu.v 236 := by eprice [y.pos]
      _ ≤ z.x * z.menu.v 236 := by
        rw [hx]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn.le 236) y.f_pos.le
      _ ≤ 0.99 * ((z.f * z.menu.v 234.5 * 1) / 10 ^ 14) := by eprice [z.pos]
      _ ≤ _ := by
        have := z.f_pos
        unfold Year.cheap Year.p
        gcongr
        exact one_le_pow₀ (by norm_num)
  · exact le_trans (by eprice [z.pos]) (price_pair y z hn hx).2.2

/-! ## Comparing programs -/

variable [Zoom] [Block] [Relay.Press] [T.Disk.Engine] [D.Geo.Widget] [Inset]
variable {p p' : Packet} {k j : Case} {v : K} {s : Stand} {U V : Set K4}

section

variable {a : Year.Cell}

theorem used {p : Packet} {k : Case} :
    a ∈ (p.docket k).cells s ↔ a ∈ k.cells ∧ (s = .ahead → p.pair) := by
  change _ ∈ k.selection p.pair s ↔ _
  cases s
  · cases hp : p.pair <;> simp [Case.selection]
  · simp [Case.selection]

theorem rank_of (ha : a ∈ (p.docket k).cells s) : k.hasRank a.rank :=
  (Case.mem_cells.mp (used.mp ha).1).2.1

theorem use_as (eqn : k.survey = j.survey) (ha : a ∈ (p.docket k).cells s)
    (hr : j.hasRank a.rank) : a ∈ (p.docket j).cells s := by
  rw [used, Case.mem_cells] at ha ⊢
  rw [← eqn]
  exact ⟨⟨ha.1.1, hr, ha.1.2.2⟩, ha.2⟩

end

/-- Comparing the same geometry at one angle. -/
structure Sync (p : Packet) (k : Case) (s : Stand) (p' : Packet) (j : Case) (t : Stand)
    (v : K) : Prop where
  year : (p.docket k).year s = (p'.docket j).year t
  survey : k.survey = j.survey
  ticket : (p.brochure k s).toTicket = (p'.brochure j t).toTicket
  ledger : (p.brochure k s).ledger v = (p'.brochure j t).ledger v

theorem Sync.identical {t} (h : Sync p k s p' j t v) (a) :
    Identical ((p.docket k).panel 0 v s a) ((p'.docket j).panel 0 v t a) := by
  have leaf : (p.brochure k s).slip.leaflet = (p'.brochure j t).slip.leaflet := by
    rw [h.ticket]
  have e : (p.brochure k s).lobby k.survey v = (p'.brochure j t).lobby j.survey v := by
    unfold Silo.Brochure.lobby
    rw [h.ticket, h.ledger, h.survey]
  exact ⟨⟨h.year, rfl, leaf, congrArg (·.base) e,
    congrArg (·.stave a) e, congrArg (·.glass a) e⟩, rfl⟩

variable [Pen.Press] [Pen.Chief] [CouponTheory]

abbrev wideThrough (p : Packet) (U : Set K4) : Prop := Avg.Wide p.y.year.B0 U

theorem less
    (hu : k.upper = j.upper) (hq : k.survey = j.survey) (hr : ∀ r, j.hasRank r → k.hasRank r)
    (h : (p.docket k).Ready) (h' : (p.docket j).Ready)
    (hw : wideThrough p U)
    (hs : (p.docket k).Stable v U)
    (he : ∀ s a, a ∈ (p.docket k).cells s → ¬j.hasRank a.rank →
      Expired ((p.docket k).stave s a v) U) :
    (p.docket k).Bridges (p.docket j) 0 0 v v U p.y.year.crewCut := by
  have le : (p.docket j).cells ≤ (p.docket k).cells :=
    fun _ _ ha => use_as hq.symm ha (hr _ (rank_of ha))
  have sync (s) : Sync p k s p j s v := by
    refine ⟨rfl, hq, rfl, ?_⟩
    unfold Packet.brochure Office.brochure
    rw [hu]
  exact h.edit h' (.zero _) (.zero _) le_rfl {
    peers := ⟨rfl, fun _ _ => rfl, rfl⟩
    wide := hw
    left := le
    right := le_rfl
    stable := fun _ _ ha => hs _ _ (le _ ha)
    identical := fun _ a _ => (sync _).identical a
    erase := fun _ _ ha hb => .inl <| he _ _ ha (fun r => hb (use_as hq ha r))
    erase' := fun _ _ ha hb => (hb ha).elim
  }

/-! ## Comparing runs -/

structure Goes (p : Packet) : Prop where
  pair : p.pair
  next : p.y.year.menu.Next p.z.year.menu
  year : p.z.year.x = p.y.year.f

/-- Set between single and pair. -/
structure Start (p p' : Packet) : Prop extends Goes p' where
  solo : p.pair = false
  now : p.now = p'.now

theorem Start.fund (g : Start p p')
    (h : (p.docket k).Ready) (h' : (p'.docket k).Ready)
    (hw : wideThrough p' U) (hs : (p'.docket k).Stable v U) :
    (p.docket k).Bridges (p'.docket k) 0 0 v v U (gap p'.y.year) := by
  have le : (p.docket k).cells ≤ (p'.docket k).cells :=
    fun _ _ ha => used.mpr ⟨(used.mp ha).1, fun _ => g.pair⟩
  have never : (p.docket k).ahead = none := by
    change (if p.pair then some _ else _) = _
    rw [g.solo]; rfl
  have sync : Sync p' k .now p k .now v :=
    ⟨congrArg (·.slip.year) g.now.symm, rfl, congrArg (·.toTicket) g.now.symm,
      congrArg (fun o => (o.brochure k).ledger v) g.now.symm⟩
  have y : (p'.docket k).y = (p.docket k).y := sync.year
  unfold Docket.Bridges; rw [← y]
  apply Docket.Coupled.symm
  refine h'.edit h (.zero _) (.zero _) (gap_le p'.y.year) {
    peers := ⟨y, fun _ f => (by simp [never] at f), congrArg (·.hall.lam) g.now.symm⟩
    wide := hw
    left := le
    right := le_rfl
    stable := fun _ _ ha => hs _ _ (le _ ha)
    identical := ?_
    erase := ?_
    erase' := fun _ _ ha hb => (hb ha).elim
  }
  · rintro (_|_) a ha
    · have := (used.mp ha).2 rfl
      simp [g.solo] at this
    · exact sync.identical a
  · rintro (_|_) a ha hb
    · right; left
      have hz : (p'.docket k).year .ahead = p'.z.year := p'.year_eq _ _ (fun _ => g.pair)
      change _ ≤ _ * ((p'.docket k).year .ahead).cheap _
      rw [hz]
      exact (leap_cost g.next g.year).1 _
    · exact (hb ha).elim

/-- Passing from pair to pinned single year. -/
structure End (p p' : Packet) : Prop extends Goes p where
  solo : p'.pair = false
  pin : p'.now = p.next.pin 0
  hall : p.hall = p'.hall

section
omit [Pen.Press] [Pen.Chief] [CouponTheory]
variable (g : End p p')
include g
omit [Relay.Press] [T.Disk.Engine] [D.Geo.Widget] [Inset] [Block] in
theorem End.y : p.z.year = p'.y.year := congrArg (·.slip.year) g.pin.symm

theorem End.sync : Sync p k .ahead p' k .now 0 :=
  ⟨(p.year_eq _ _ (fun _ => g.pair)).trans g.y, rfl,
    congrArg (·.toTicket) g.pin.symm, by
    change _ = (p'.now.brochure k).ledger 0
    rw [g.pin, Office.brochure_pin]; rfl⟩

end

theorem End.fund (g : End p p')
    (h : (p.docket k).Ready) (h' : (p'.docket k).Ready)
    (hw : wideThrough p' U)
    (hs : ∀ a ∈ (p.docket k).cells .ahead, ((p.docket k).snap 0 .ahead a).Stable U)
    (sub : U ⊆ V) (hw' : wideThrough p V)
    (hs' : ∀ a ∈ (p.docket k).cells .ahead, ((p.docket k).snap 0 .ahead a).Stable V)
    (he : ∀ a ∈ (p.docket k).cells .now, Expired ((p.docket k).stave .now a 0) V) :
    (p.docket k).Bridges (p'.docket k) 0 0 0 0 U (gap p'.y.year) := by
  refine h.advance h' (.zero _) (.zero _) ?_ {
    future := by
      change (if p.pair then some p.z.year else _) = _
      rw [ite_eq_left g.pair, g.y]
      rfl
    solo := by
      change (if p'.pair then some _ else _) = _
      rw [g.solo];rfl
    lam := congrArg (·.lam) g.hall
    wide := hw
    cells := by
      change (if p.pair then k.cells else _) = _
      rw [ite_eq_left g.pair];rfl
    stable := hs
    identical := fun a _ => g.sync.identical _
    platform := ⟨V, sub, hw', hs', fun a ha => .inl (he _ ha)⟩
  }
  rw [← g.y]
  exact (leap_cost g.next g.year).2

/-! ## Spending a license -/

omit [CouponTheory]

variable {τ τ' : K → K → Prop}

theorem win
    (l : p.License k τ) (r : p'.License j τ')
    (no : k.morning = false) (no' : j.morning = false)
    (hh : p.hall = p'.hall) (hw : p.wall v = p'.wall v)
    {q} (h : (p.docket k).Bridges (p'.docket j) 0 0 v v U q) :
    ∃ win > 0,
      ((p.docket k).office 0).Cross ((p'.docket j).office 0) v v U q win := by
  refine ⟨_, win_pos p.y.year, h.cross l.bedside r.bedside ?_⟩
  intro x hx
  refine ⟨?_, .inr (congrFun hw x)⟩
  dsimp only [Packet.docket]
  rw [no, no', hh]

theorem matching
    (l : p.License k τ) (r : p.License j τ)
    (no : k.morning = false) (no' : j.morning = false)
    {U} (h : ∀ v, (p.docket k).Bridges (p.docket j) 0 0 v v (atSlice U v) p.y.year.crewCut) :
    ((p.docket k).office 0).Match ((p.docket j).office 0) U p.y.year.crewCut 0 := by
  intro v
  obtain ⟨_, pos, e⟩ := win l r no no' rfl rfl (h v)
  exact e.weaken le_rfl pos.le

theorem cheap
    (l : p.License k τ)
    {U} (h : ∀ v g, (p.docket k).Trusted g →
      Light (atSlice U v) p.y.year.crewCut ((p.docket k).ticket 0 v g)) :
    ((p.docket k).office 0).Cheap U p.y.year.crewCut := by
  intro g hg x hx
  rw [Docket.load_eq]
  exact (h x.1 _ (l.bedside.patch hg)).load _ hx

omit [Request] [Design] [Forecast] [Block]
    [Inset] [D.Geo.Widget] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [Relay.Press] in
theorem rotate (h : k.upper → ∀ u t, τ' u t → τ u t) :
    Packet.Rotation k τ (cadence τ') := by
  rintro _ ⟨u, t, H, rfl⟩
  apply Packet.Beats.time rfl
  intro he v
  change τ (v + u - v) t
  rw [add_sub_cancel_left]
  exact h he _ _ H

variable [Marshal.Theory] [Crew.Theory] [Relay.Loom] [Relay.Facia] [Relay.Grain]
variable {dw : ℝ} {μ spin : K} {tank : Cloth K}

theorem based (l : p.License k τ) {base}
    (hw : Price p.y.year.crewRadius (base - Function.uncurry (p.pivot k))) :
    (concert p dw μ spin τ tank).Based ((p.docket k).office 0) base :=
  ⟨rfl, rfl, (l.ready.strong l.bedside (.zero _)).toOK, hw⟩

theorem sharp
    (l : p.License k τ) (hτ : k.upper → ∀ u t, τ' u t → τ u t)
    {base} (hw : Price p.y.year.crewRadius (base - Function.uncurry (p.pivot k)))
    {F : Face} (free : ((p.docket k).office 0).Free (F.pocket 10) p.y.year.crewCut)
    (wind : ∀ a ∈ levels, (p.docket k).Windy ⟨fun _ => F.probes a⟩ ∧
      ∀ b ∈ F.probes a, ∀ t ∈ delta, (p.docket k).alpha (b t) = 1) :
    (concert p dw μ spin τ tank).Sharp F (cadence τ') ((p.docket k).office 0) base where
  toBased := based l hw
  strong := l.ready.strong l.bedside (.zero _)
  spin := l.ready.spin l.bedside (.zero _) (l.kicker.rotary (rotate hτ))
  free := free
  tracks a ha _ hg _ hon :=
    l.ready.eff_on l.bedside (.zero _) (wind a ha).1 (.zero _ _)
      (fun b hb => .inl ((wind a ha).2 b hb)) hg hon

end

/-! ## Breadth of the comparison sets -/

variable [Zoom] [Block]

namespace Qualified
variable {F : Face} {y : Year} {target : Set Pin} {group : Set Turn}
variable (h : Qualified F y target group)
variable {a t : ℝ}
include h

theorem through {U : Set Pin} (hu : Avg.Wide F.width U) (v) : Avg.Wide y.B0 (atSlice U v) := by
  intro x hx z hz
  refine hu (v, x) hx (show High F.width (v - v, z - x) from ?_)
  rw [h.width_eq, sub_self]
  exact High.pair .zero (hz.mono (fees y).B0)

theorem wide (ha : a ∈ levels) (v) : Avg.Wide y.B0 (atSlice (F.zone a) v) :=
  h.through (h.stable a ha) v

variable [FaceTheory]

theorem cold (ha : a ∈ levels) (ht : t ∈ thresholds) (v) :
    Avg.Wide y.B0 (atSlice (F.cold a t) v) :=
  h.through ((FaceTheory.valid h.toOK _ ha).coldDisc _ ht) v

theorem packet (ha : a ∈ levels) (v) : Avg.Wide y.B0 (atSlice (F.pocket a) v) :=
  h.through (FaceTheory.valid h.toOK _ ha).pocketDisc v

end Qualified

/-! ## Frame symmetries and muffler -/

open Silo Relay
variable [Grain] [Peaks] [Loom] [Facia]

structure FrameSetup (b : Brochure) (τ : K → K → Prop) : Prop where
  safe : Wallet.FrameSafe b
  tick : ∀ v u t, τ u t → Wallet.Tick b v (v + u) t
  pos : 0 < b.slip.X
  price : ExactPrice (-b.slip.year.x) b.slip.X

variable {τ : K → K → Prop}

omit [Block] [Grain] [Peaks] [Loom] [Facia] in
theorem brochure_tick {p : Packet} {k : Case} (h : p.Still k τ) (s v u t)
    (hu : k.upper → τ u t) :
    Wallet.Tick (p.brochure k s) v (v + u) t := by
  by_cases e : k.upper
  · have f := h.graze_time e s _ _ (hu e) v
    exact ⟨h.nom_time e s _ _ (hu e) _, fun _ _ _ => (f _ _ _).1,
      fun _ _ _ => (f _ _ _).2.1, fun _ _ => (f _ 0 _).2.2⟩
  · have a := h.nom_still e s
    have b : Wallet.Still (p.brochure k s) :=
      ⟨a.toric, a.rev, a.const, h.blank e s⟩
    exact b.tick ..

namespace FrameSetup
variable {y z : Brochure} (hy : FrameSetup y τ)
variable {dw : ℝ} {μ : K} {windy : Bool}
include hy

theorem echoes {g} (h : g ∈ cadence τ) (x : Pin) :
    Wallet.Echoes y x.1 (g.act x).1 x.2 (g.act x).2 := by
  rcases h with ⟨u, t, m, rfl⟩
  rw [shift_act]
  exact hy.safe.echo (hy.tick _ _ _ m) _

theorem value (P : Panel) {g} (h : g ∈ cadence τ) (x : Pin) :
    P.value y (g.act x) = P.value y x := by
  have f := hy.echoes h x
  cases P
  · exact f.wide
  · exact f.hi
  · exact f.lo

theorem masked [Muffle.Theory] [GenericAPI.SizeTheory] (P : Panel) :
    (castPart P dw μ windy y z).Masked (cadence τ) := by
  refine sootK_masked hy.pos hy.price rfl ?_ (fun _ _ => Iff.rfl) ?_
    (fun _ h => hy.value _ h) (fun _ h => cadence_add h)
  · cases P
    · exact hy.safe.lifts.wide
    · exact hy.safe.lifts.hi
    · exact hy.safe.lifts.lo
  · intro a ha x hx z hz
    have b := hy.safe.width.panel (.inl (hz.price.mono ?_)) P
    have a' : a ∈ Set.Icc (-17.6) 17.6 :=
      ⟨le_trans (by norm_num) ha.1, ha.2.trans (by norm_num)⟩
    exact (b.cap a').mp hx
    change y.slip.year.x * _ ≤ _
    eprice [y.slip.year.pos]

open Ext.Stage Radial.Stage
variable [Bell] [Aperture] [Vista] [AlmanacTables]

theorem link [Muffle.Theory] {i : Hy Input} {l : Hy (Ledger ℝ)}
    (hX : Reads y.slip.X i.almanac.X)
    (hp : ∀ [UIdx], y.print = imprint i) (hl : (y.ledger 0).Link l)
    (fixed : ∀ v, τ v 0) (P : Panel) :
    (castPart P dw μ windy y y).Link 0 (setup i l P) := by
  have a := hy.safe.link hl
  have b := a.facet P
  have c := a.atlas
  simp only [hp] at b c
  refine ⟨⟨b.score, fun _ _ => b.normal (Set.mem_univ _)⟩, ?_⟩
  intro u _ v _ lt
  refine soot_model hy.pos lt hX ?_
  intro ⟨w, x⟩ _ r hr
  have f := hy.value P (g := shift w 0) ⟨_, _, fixed _, rfl⟩ (0, x)
  rw [shift_act] at f
  have e : AxK.shiftT 0 x = x := by
    ext i
    cases i using Fin.cases
    · exact add_zero _
    · rfl
  simp only [zero_add, e] at f
  rw [f]
  cases P
  · exact c.wide (Set.mem_univ _) hr.snd
  · exact c.hi (Set.mem_univ _) hr.snd
  · exact c.lo (Set.mem_univ _) hr.snd

end FrameSetup

end

/-!
# Sweep packets at a face

Geometry for activation, and wave-program consequences.
Go by room panel (wide/upper/lower) and solver case. See ADS
`rattach`. Once each day has passed the geometry and currency
checks, including comparisons between days, we apply:

* sweep face geometry from `Range.Palette` to control the
  sweep regions themselves (shining);
* relay-geometry guards at particular layer ranks to justify
  edits of calls on those regions.

A key point is that we need these guards also for pair runs.
For example, even calls on day two must respect the day-one
zone and the shoulder. At the renewal we edit for day-two
purpose on a smaller zone, where we have finer guards at the
day-two rate; but we also have access to an outer platform
for the edit where the day-one rate applies.
-/

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

open Silo Relay
open Marshal
open Crown (Stand)

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [Loom] [Facia]
variable [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset]

abbrev stub (p : Packet) (dw : ℝ) (k : Case) : Coupon :=
  ⟨p.brochure k .now, p.brochure k .ahead, p.pair, dw⟩

abbrev gate (p : Packet) (dw : ℝ) (μ : K) (k : Case) (P : Panel) : Face :=
  (stub p dw k).face μ P

def rule (k : Case) (τ : K → K → Prop) := if k.upper then τ else fun _ _ => True

abbrev bull (p : Packet) : Set Pin := {x | p.hall.floor x.2 ≤ 0.2}

structure Toll (p : Packet) (dw : ℝ) (μ : K) (τ : K → K → Prop) (k : Case) (P : Panel) :
    Prop where
  lane (s) : (p.brochure k s).hall.lane = .main
  night : k.morning = false
  ranks (j) : k.hasRank j → 3 ≤ j ∧ Wallet.used P j
  pos : 0 < p.hall.d
  solo : ¬p.pair → p.next = p.now
  setup (s) : FrameSetup (p.brochure k s) (rule k τ)
  shines : (stub p dw k).Shines μ P
  sealed' : Wallet.Sealed (stub p dw k)
  license : p.License k τ

omit [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset] [Grain] [Peaks] [Loom] [Facia] [Block] in
theorem day_of (p : Packet) (dw : ℝ) (k : Case) (s : Stand) :
    ∃ d, p.brochure k s = (stub p dw k).day d := by
  cases s
  exact ⟨true, rfl⟩
  exact ⟨false, rfl⟩

variable {p : Packet} {dw : ℝ} {μ : K} {τ : K → K → Prop} {k : Case} {P : Panel}

namespace Toll

variable (h : Toll p dw μ τ k P)
include h

theorem qualified :
    Qualified (gate p dw μ k P) p.y.year (bull p) (cadence (rule k τ)) where
  toOK := h.shines.ok
  pays := h.shines.pays
  width_eq := rfl
  length_le := h.shines.length_le
  pocket _ := h.shines.target _
  horizontal := h.shines.horizontal
  score _ g x := ((h.setup .ahead).echoes g x).score P
  normal _ g x _ _ := ((h.setup .ahead).echoes g x).normal P

theorem alpha {x} (hx : x ∈ (gate p dw μ k P).zone 10) :
    (p.docket k).alpha x = 1 := by
  change (if k.morning then _ else (fun x : Pin => ramp p.hall x.2)) x = 1
  rw [h.night, ite_eq_right (by decide : ¬ false = true)]
  apply ramp.outer h.pos
  apply le_trans _ ((h.sealed'.shore x.1).high P hx).le
  exact mul_le_of_le_one_left (pow_pos h.pos _).le (by norm_num)

theorem probe_alpha [FaceTheory] {a} (ha : a ∈ levels) {b} (hb : b ∈ (gate p dw μ k P).probes a)
    (t) (ht : t ∈ delta) : (p.docket k).alpha (b t) = 1 :=
  h.alpha (h.shines.ok.mono ha (by norm_num [levels]) ha.2
    (((FaceTheory.valid h.shines.ok a ha).stays _ hb ht).1))

variable {s : Stand} {a : Year.Cell} {v : K} {U : Set K4}
variable (ha : a ∈ (p.docket k).cells s)
include ha

theorem rank : Wallet.used P a.rank := (h.ranks _ (rank_of ha)).2

theorem call (v) :
    a ∈ Relay.Press.cells k.survey.crop ∧
      (p.docket k).stave s a v = Wallet.stave (p.brochure k s) v k.survey.crop a := by
  have sec : sector .main a = .relay := sector_relay.mpr
    ⟨(h.ranks _ (rank_of ha)).1, rfl⟩
  refine ⟨(mem_cells_relay sec).mp (Case.mem_cells.mp (used.mp ha).1).1, ?_⟩
  change Ticket.stave (p.brochure k s).toTicket _ _ _ = _
  unfold Ticket.stave
  have e : sector (p.brochure k s).hall.lane a = .relay := by rw [h.lane s]; exact sec
  rw [e]

theorem fence (l : Wallet.secure (p.brochure k s) v a.rank U) (e) :
    D.Scope.Fenced (((p.docket k).stave s a v).wing e) U := by
  rw [(h.call ha v).2]
  exact fun _ _ t => l ⟨_, _, (h.call ha v).1, rfl, e, t⟩

variable [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory]

theorem expired (wide : wideThrough p U) (l : Wallet.expires (p.brochure k s) v a.rank U) :
    Expired ((p.docket k).stave s a v) U := by
  apply h.license.ready.expired ha wide
  rw [(h.call ha v).2]
  exact fun e _ x c => l x ⟨_, _, (h.call ha v).1, rfl, .inr ⟨e, c⟩⟩

theorem clean (wide : wideThrough p U) (l : Wallet.clear (p.brochure k s) v a.rank U)
    {x} (hx : x ∈ U) : ((p.docket k).snap v s a).Clean x := by
  apply h.license.ready.clean ha wide _ hx
  rw [(h.call ha v).2]
  exact fun e i x y z w u => l u ⟨_, _, (h.call ha v).1, rfl, e, i, x, y, z, w, rfl⟩

theorem stable (wide : wideThrough p U) (l : Wallet.secure (p.brochure k s) v a.rank U) :
    ((p.docket k).snap v s a).Stable U :=
  h.license.ready.secure ha wide (h.fence ha l)

omit ha

theorem stable_zone {r} (hr : r ∈ levels) (v) :
    (p.docket k).Stable v (atSlice ((gate p dw μ k P).zone r) v) := by
  intro s a ha
  apply h.stable ha (h.qualified.wide hr v)
  obtain ⟨d, e⟩ := day_of p dw k s
  rw [e]
  exact ((h.sealed'.patrol v).zone hr P _ (h.rank ha)).secure d

theorem clean_zone (ha : a ∈ (p.docket k).cells s)
    {r} (hr : r ∈ levels) {x} (hx : (v, x) ∈ (gate p dw μ k P).zone r) :
    ((p.docket k).snap v s a).Clean x := by
  apply h.clean ha (h.qualified.wide hr v) _ hx
  obtain ⟨d, e⟩ := day_of p dw k s
  rw [e]
  exact ((h.sealed'.patrol v).zone hr P _ (h.rank ha)).clear d

theorem free : ((p.docket k).office 0).Free ((gate p dw μ k P).pocket 10) p.y.year.crewCut := by
  intro v x hx
  have r : 10 ∈ levels := by norm_num [levels]
  have stay : disc (p.docket k).top x ⊆ atSlice ((gate p dw μ k P).zone 10) v :=
    h.qualified.wide r v _ hx.1
  exact CouponTheory.free h.license.ready h.license.bedside (.zero _) le_rfl
    (fun _ _ ha => pristine_blank (fun _ hy => h.clean_zone ha r (stay hy)) rfl _)
    (fun _ hy => h.alpha (stay hy))

variable [FaceTheory] {r t : ℝ} {j : Case}

theorem cold_less (hr : r ∈ levels) (ht : t ∈ thresholds)
    (l : (p.docket j).Ready) (u : k.upper = j.upper) (q : k.survey = j.survey)
    (rk : ∀ a, j.hasRank a → k.hasRank a)
    (fade : ∀ a, k.hasRank a → ¬j.hasRank a → Coupon.fades P a)
    (v) : (p.docket k).Bridges (p.docket j) 0 0 v v
      (atSlice ((gate p dw μ k P).cold r t) v) p.y.year.crewCut := by
  have W := h.qualified.cold hr ht v
  refine less u q rk h.license.ready l W ?_ ?_
  · intro s a ha
    apply h.stable ha W
    obtain ⟨d, e⟩ := day_of p dw k s
    rw [e]
    exact h.shines.secure d v (h.rank ha) r hr t ht
  · intro s a ha hj
    apply h.expired ha W
    obtain ⟨d, e⟩ := day_of p dw k s
    rw [e]
    exact h.shines.expires d v (fade _ (rank_of ha) hj) r hr t ht

theorem cold_light (hr : r ∈ levels) (ht : t ∈ thresholds)
    (fade : ∀ a, k.hasRank a → Coupon.fades P a)
    (v g) (m : (p.docket k).Trusted g) :
    Light (atSlice ((gate p dw μ k P).cold r t) v) p.y.year.crewCut
      ((p.docket k).ticket 0 v g) := by
  have W := h.qualified.cold hr ht v
  refine CouponTheory.cheap h.license.ready (.zero _) le_rfl W ?_ m
  intro s a ha
  left
  apply h.expired ha W
  obtain ⟨d, e⟩ := day_of p dw k s
  rw [e]
  exact h.shines.expires d v (fade _ (rank_of ha)) r hr t ht

theorem pocket_less
    (l : (p.docket j).Ready) (u : k.upper = j.upper) (q : k.survey = j.survey)
    (rk : ∀ a, j.hasRank a → k.hasRank a)
    (v)
    (fade : ∀ d a, k.hasRank a → ¬j.hasRank a →
      Wallet.expires ((stub p dw k).day d) v a (atSlice ((gate p dw μ k P).pocket 10) v)) :
    (p.docket k).Bridges (p.docket j) 0 0 v v
      (atSlice ((gate p dw μ k P).pocket 10) v) p.y.year.crewCut := by
  have hr : 10 ∈ levels := by norm_num [levels]
  have W := h.qualified.packet hr v
  refine less u q rk h.license.ready l W ?_ ?_
  · intro s a ha
    apply h.stable ha W
    obtain ⟨d, e⟩ := day_of p dw k s
    rw [e]
    exact h.shines.pocket d v (h.rank ha) 10 hr
  · intro s a ha hj
    apply h.expired ha W
    obtain ⟨d, e⟩ := day_of p dw k s
    rw [e]
    exact fade d _ (rank_of ha) hj

end Toll

/-! ## Comparisons across days

Along with solver comparison we must exhibit a geometric overlap
of the sweep faces (at one slice). -/
section
omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Loom] [Facia]
omit [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset]

structure Mirrors (r s : Face) (v : K) : Prop where
  zone (a) : atSlice (r.zone a) v = atSlice (s.zone a) v
  pocket (a) : atSlice (r.pocket a) v = atSlice (s.pocket a) v
  cold (a t) : atSlice (r.cold a t) v = atSlice (s.cold a t) v
  probes (a) : fixed (r.baseProbes a) v = fixed (s.baseProbes a) v
  T : r.frame.T = s.frame.T

theorem Overlap.mirrors {F G G' : Face} {a b v}
    (h : Overlap F G a b v) (k : Mirrors G' G v) :
    Overlap F G' a b v where
  zone := (k.zone b).subset.trans h.zone
  pocket := (k.pocket b).subset.trans h.pocket
  cold := (k.cold ..).subset.trans h.cold
  probes := (k.probes b).subset.trans h.probes
  T := h.T.trans (le_of_eq k.T.symm)

theorem overlap {F G : Face} (h : Coupon.Follows F G) (ok : F.OK)
    {a b} (ha : a ∈ levels) (hb : b ∈ levels) (e : b ≤ a) (v) :
    Overlap F G a b v where
  zone _ x := ok.mono hb ha e (h.zone b hb x)
  pocket _ x := ⟨ok.mono hb ha e (h.pocket b hb x).1, (h.pocket b hb x).2⟩
  cold _ x := F.cold_mono a (by norm_num : (0.2 : ℝ) ≤ 0.5)
    ⟨ok.mono hb ha e (h.cold b hb x).1, (h.cold b hb x).2⟩
  probes _ x := Face.probes_mono ok hb ha e (F.base_subset _ (h.probes b hb x))
  T := h.rate

end

namespace Toll

variable {p' : Packet} {τ' : K → K → Prop}
    (h : Toll p dw μ τ k P) (h' : Toll p' dw μ τ' k P)

include h h'

omit h' in
theorem stub_eq (g : Start p p') : stub p dw k = (stub p' dw k).single false := by
  change (⟨p.now.brochure k, p.next.brochure k, p.pair, dw⟩ : Coupon) = _
  rw [h.solo (by rw [g.solo]; decide), g.solo, g.now]
  rfl

theorem overlap_start (g : Start p p') {a b}
    (ha : a ∈ levels) (hb : b ∈ levels) (e : b ≤ a) (v) :
    Overlap (gate p dw μ k P) (gate p' dw μ k P) a b v := by
  apply overlap _ h.shines.ok ha hb e
  unfold gate
  rw [h.stub_eq g]
  exact h'.shines.into_pair g.pair

def freeze (b : Brochure) : Brochure :=
  ⟨b.toTicket, fun _ => b.ledger 0⟩

omit h h' [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset] [Block] [Grain] [Peaks]
    [Loom] [Facia] in
theorem freeze_end (g : End p p') :
    p'.now.brochure k = freeze (p.next.brochure k) := by
  rw [g.pin]
  cases k <;> rfl

omit h h' [Relay.Press] [D.Geo.Widget] [T.Disk.Engine] [Inset] [Peaks] in
theorem mirror_frozen (b : Brochure) :
    Mirrors ((⟨freeze b, freeze b, false, dw⟩ : Coupon).face μ P)
      ((⟨b, b, false, dw⟩ : Coupon).face μ P) 0 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl⟩

omit h in
theorem mirror_end (g : End p p') :
    Mirrors (gate p' dw μ k P) (((stub p dw k).single true).face μ P) 0 := by
  have stub_eq : stub p' dw k =
      ⟨freeze (p.next.brochure k), freeze (p.next.brochure k), false, dw⟩ := by
    change (⟨p'.now.brochure k, p'.next.brochure k, p'.pair, dw⟩ : Coupon) = _
    rw [h'.solo (by rw [g.solo]; decide), g.solo, freeze_end g]
  rw [gate, stub_eq]
  exact mirror_frozen (p.next.brochure k)

theorem overlap_end (g : End p p') {a b}
    (ha : a ∈ levels) (hb : b ∈ levels) (e : b ≤ a) :
    Overlap (gate p dw μ k P) (gate p' dw μ k P) a b 0 :=
  (overlap (h.shines.out_of_pair g.pair) h.shines.ok ha hb e 0).mirrors (h'.mirror_end g)

variable [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory]

theorem pass_start (g : Start p p') {r} (hr : r ∈ levels) (v) :
    (p.docket k).Bridges (p'.docket k) 0 0 v v
      (atSlice ((gate p' dw μ k P).zone r) v) (gap p'.y.year) :=
  g.fund h.license.ready h'.license.ready (h'.qualified.wide hr v) (h'.stable_zone hr v)

theorem stable_end (g : End p p') {r} (hr : r ∈ levels)
    {a} (ha : a ∈ (p.docket k).cells .ahead) :
    ((p.docket k).snap 0 .ahead a).Stable (atSlice ((gate p' dw μ k P).zone r) 0) := by
  apply h.license.ready.secure' ha
  · change Avg.Wide ((p.roster k).year .ahead).B0 _
    rw [p.year_eq _ _ (fun _ => g.pair)]
    change Avg.Wide p.z.year.B0 _
    rw [g.y]
    exact h'.qualified.wide hr 0
  · apply h.fence ha
    -- security from the solo run applies also to the older call
    have sec : Wallet.secure (p'.now.brochure k) 0 a.rank _ :=
      ((h'.sealed'.patrol 0).zone hr P _ (h.rank ha)).secure false
    rw [freeze_end g] at sec
    exact sec

/-- Non-wide panels use a tighter zone even as platform. -/
theorem pass_end (g : End p p') {r} (hr : r ∈ levels) (n : P ≠ .wide) :
    (p.docket k).Bridges (p'.docket k) 0 0 0 0
      (atSlice ((gate p' dw μ k P).zone r) 0) (gap p'.y.year) := by
  have l : -9 ∈ levels := by norm_num [levels]
  have W := h.qualified.wide l 0
  refine g.fund h.license.ready h'.license.ready (h'.qualified.wide hr 0)
    (fun _ ha => h.stable_end h' g hr ha) ?_ W ((h.stable_zone l 0) .ahead) ?_
  · intro x hx
    have t : 10 ∈ levels := by norm_num [levels]
    have z := (h'.mirror_end g).zone 10
    exact (h.sealed'.patrol 0).promise g.pair P n
      (z.subset (h'.shines.ok.mono hr t hr.2 hx))
  · intro a ha
    exact h.expired ha W ((h.sealed'.patrol 0).zone_exp P _ (h.rank ha))

/-- On the wide panel, we get a stronger estimate than mere nesting
at equal levels: we can even use the cold band of the prior solo run
as a platform. -/
theorem pass_end_wide [FaceTheory] {o : Packet} {τ₀}
    (old : Toll o dw μ τ₀ k P)
    (high : (stub p dw k).HighReady μ)
    (st : Start o p) (g : End p p') {r} (hr : r ∈ levels) (u : P = .wide) :
    (p.docket k).Bridges (p'.docket k) 0 0 0 0
      (atSlice ((gate p' dw μ k P).zone r) 0) (gap p'.y.year) := by
  subst P
  have t : 10 ∈ levels := by norm_num [levels]
  have j : 0.8 ∈ thresholds := by norm_num [thresholds]
  have W := old.qualified.cold t j 0
  rw [show o.y = p.y from congrArg (·.slip) st.now] at W
  refine g.fund h.license.ready h'.license.ready (h'.qualified.wide hr 0)
    (fun _ ha => h.stable_end h' g hr ha) ?_ W ?_ ?_
  · unfold gate
    rw [old.stub_eq st]
    exact fun x hx => high.passes g.pair
      (((h'.mirror_end g).zone 10).subset (h'.shines.ok.mono hr t hr.2 hx))
  · intro a ha
    apply h.stable ha W
    unfold gate
    rw [old.stub_eq st]
    exact high.stale g.pair 0 (h.rank ha)
  · intro a ha
    apply h.expired ha W
    change Wallet.expires (p.now.brochure k) _ _ _
    rw [← st.now]
    exact old.shines.expires false 0 (h.rank ha rfl) _ t _ j

end Toll

/-! ## Fair: all booths together -/

abbrev topStub (p : Packet) (dw : ℝ) := stub p dw .wide

abbrev bottomStub (p : Packet) (dw : ℝ) := stub p dw .low

abbrev highGate (p : Packet) (dw : ℝ) (μ : K) := (topStub p dw).face μ

abbrev lowGate (p : Packet) (dw : ℝ) (μ : K) := (bottomStub p dw).face μ .lower

structure Fair (p : Packet) (dw : ℝ) (μ : K) (τ : K → K → Prop) : Prop where
  high : (topStub p dw).HighReady μ
  low : (bottomStub p dw).LowReady μ
  A : Toll p dw μ τ .wide .wide
  B : Toll p dw μ τ .high .upper
  C : Toll p dw μ τ .low .lower
  small : Toll p dw μ τ .sharp .lower
  slate : p.License .slate τ

variable {tank : Cloth K} {spin : K}

namespace Fair

variable (h : Fair p dw μ τ)
include h

theorem duel (solo : p.pair = false) (birth : p.y.age = 0) :
    Duel (highGate p dw μ .wide) (highGate p dw μ .upper) p.y.year :=
  (h.high.daybreak birth solo).duel

theorem nest : Nest (highGate p dw μ .wide) (highGate p dw μ .upper) := by
  have a : 8.6 ∈ levels := by norm_num [levels]
  have b : 8.8 ∈ levels := by norm_num [levels]
  have e : (8.6 : ℝ) ≤ 8.8 := by norm_num
  have z : (highGate p dw μ .upper).zone 8.6 ⊆ (highGate p dw μ .wide).zone 8.8 :=
    fun x hx => h.high.wide.ok.mono a b e ((h.A.sealed'.shore x.1).nest a hx)
  exact {
    zone := z
    pocket := fun _ hx => ⟨z hx.1, hx.2.1, (by intro k; contradiction)⟩
    probes := (h.high.nest _ a).trans (Face.probes_mono h.high.wide.ok a b e)
    T := le_max_left _ _
  }

variable [Pen.Press] [Pen.Chief] [Stave.Theory] [CouponTheory] [FaceTheory]

theorem play : Playbook p (concert p dw μ spin τ tank) where
  coldA := h.A.cold_light (by norm_num [levels]) (by norm_num [thresholds]) (by
    simp only [Coupon.fades]; decide)
  coldB v _ ha _ ht :=
    h.B.cold_less ha ht h.A.license.ready rfl rfl (by decide)
      (by simp only [Coupon.fades]; decide) v
  coldC v _ ha _ ht :=
    h.C.cold_less ha ht h.slate.ready rfl rfl (by decide)
      (by simp only [Coupon.fades]; decide) v
  sharpC v := by
    apply h.C.pocket_less h.small.license.ready rfl rfl (by decide) v
    have lt : ∀ a, Case.low.hasRank a → ¬Case.sharp.hasRank a → a ≤ 7 := by decide
    intro d a i j
    exact h.low.expires d v (lt a i j)

variable {p' : Packet} {τ' : K → K → Prop} {tank' : Cloth K} (h' : Fair p' dw μ τ')
include h'

omit [FaceTheory] in
theorem start (g : Start p p') (v : K)
    (light : p.sun v = p'.sun v) (wall : p.wall v = p'.wall v)
    (change : Price (gap p'.y.year) (tank - tank')) :
    (concert p dw μ spin τ tank).Meets (concert p' dw μ spin τ' tank') v ∧
    Passbook p p' (concert p' dw μ spin τ' tank') v := by
  have u : 8.8 ∈ levels := by norm_num [levels]
  have l : 8.5 ∈ levels := by norm_num [levels]
  have a := h.A.pass_start h'.A g u v
  have b := h.B.pass_start h'.B g l v
  have c := h.C.pass_start h'.C g l v
  have hall : p.hall = p'.hall := congrArg (·.hall) g.now
  refine ⟨?_, a, b, c⟩
  exact {
    years := Or.inl (congrArg (·.slip.year) g.now.symm)
    lam := congrArg (·.lam) hall
    spin := rfl
    sun := light
    tank := change
    a := by
      rw [show (concert p dw μ spin τ tank).endA = 8.8 from congrArg span g.solo]
      exact h.A.overlap_start h'.A g u u le_rfl _
    b := h.B.overlap_start h'.B g l l le_rfl _
    c := h.C.overlap_start h'.C g l l le_rfl _
    A := win h.A.license h'.A.license rfl rfl hall wall a
    B := win h.B.license h'.B.license rfl rfl hall wall b
    C := win h.C.license h'.C.license rfl rfl hall wall c
  }

theorem advance {o : Packet} {τ₀} (old : Fair o dw μ τ₀)
    (st : Start o p) (g : End p p')
    (light : p.sun 0 = p'.sun 0) (wall : p.wall 0 = p'.wall 0) :
    (concert p dw μ spin τ tank).Meets (concert p' dw μ spin τ' tank) 0 ∧
    Passbook p p' (concert p' dw μ spin τ' tank) 0 := by
  have u : 8.8 ∈ levels := by norm_num [levels]
  have w : 9.5 ∈ levels := by norm_num [levels]
  have l : 8.5 ∈ levels := by norm_num [levels]
  have a := h.A.pass_end_wide h'.A old.A h.high st g u rfl
  have b := h.B.pass_end h'.B g l (by decide)
  have c := h.C.pass_end h'.C g l (by decide)
  refine ⟨?_, a, b, c⟩
  exact {
    years := Or.inr ⟨g.pair, g.y.symm⟩
    lam := congrArg (·.lam) g.hall
    spin := rfl
    sun := light
    tank := by
      change Price _ (tank - tank)
      rw [sub_self]
      exact Price.zero
    a := by
      rw [show (concert p dw μ spin τ tank).endA = 9.5 from congrArg span g.pair]
      exact h.A.overlap_end h'.A g w u (by norm_num)
    b := h.B.overlap_end h'.B g l l le_rfl
    c := h.C.overlap_end h'.C g l l le_rfl
    A := win h.A.license h'.A.license rfl rfl g.hall wall a
    B := win h.B.license h'.B.license rfl rfl g.hall wall b
    C := win h.C.license h'.C.license rfl rfl g.hall wall c
  }

end Fair

abbrev field (g : Cloth K) : Sheet := fun x => g x.2

abbrev sun (p : Packet) : Sheet := Function.uncurry p.sun

abbrev loan (p : Packet) : ℝ :=
  50 * (bif p.pair then 1000 * p.z.year.farPay else p.y.year.farPay)

def Wind (p : Packet) (dw : ℝ) (μ : K) (k : Case) (P : Panel) : Prop :=
  ∀ a ∈ levels, (p.docket k).Windy ⟨fun _ => (gate p dw μ k P).probes a⟩

variable [Pen.Press] [Pen.Chief]

structure Tuned (p : Packet) (dw : ℝ) (μ spin : K) (τ : K → K → Prop) (tank : Cloth K) :
    Prop where
  fair : Fair p dw μ τ
  years : p.pair = true → Goes p
  small : |spin| ≤ 1 / 2
  light : Style p.y.year (cadence τ) (highGate p dw μ .wide) 10 (sun p)
  holds : Style p.y.year (cadence fun _ _ => True) (lowGate p dw μ) 10 (field tank)
  fuel : Price p.y.year.crewRadius (field tank - Function.uncurry p.tank)
  zenith : PriceOn ((highGate p dw μ .wide).zone 10 ∩ bull p)
    (loan p) (vacuum p.lam (sun p))
  debt : PriceOn ((lowGate p dw μ).zone 10 ∩ bull p)
    (loan p) (((p.docket .slate).office 0).eff (field tank))
  A : Wind p dw μ .wide .wide
  B : Wind p dw μ .high .upper
  C : Wind p dw μ .sharp .lower

section

variable [Marshal.Theory] [Crew.Theory] [Stave.Theory] [CouponTheory] [FaceTheory]

theorem Toll.beat (h : Toll p dw μ τ k P) (w : Wind p dw μ k P)
    {base} (hw : Price p.y.year.crewRadius (base - Function.uncurry (p.pivot k))) :
    (concert p dw μ spin τ tank).Sharp (gate p dw μ k P) (cadence (rule k τ))
      ((p.docket k).office 0) base :=
  sharp h.license (by intro u; rw [rule, ite_eq_left u]; exact fun _ _ x => x)
    hw h.free fun a ha => ⟨w a ha, fun _ b => h.probe_alpha ha b⟩

theorem Tuned.good [Muffle.Theory] [GenericTheory]
    (x : Tuned p dw μ spin τ tank) : (concert p dw μ spin τ tank).Good := by
  have h := x.fair
  have play := h.play (spin := spin) (tank := tank)
  have eqn : Price p.y.year.crewRadius (sun p - sun p) := by rw [sub_self]; exact Price.zero
  exact {
    years b := ⟨(x.years b).next, (x.years b).year⟩
    spin := x.small
    hi := cadence_shifts
    lo := cadence_shifts
    dirA := rfl
    dirB := rfl
    dirC := rfl
    geoA := h.A.qualified
    geoB := h.B.qualified
    geoC := h.C.qualified
    maskA := (h.A.setup .now).masked _
    maskB := (h.B.setup .now).masked _
    maskC := (h.C.setup .now).masked _
    nest := h.nest
    sun := x.light
    tank := x.holds
    inA := x.zenith
    inC := x.debt
    A := h.A.beat x.A eqn
    B := h.B.beat x.B eqn
    L := based h.slate x.fuel
    C := based h.C.license x.fuel
    C' := h.small.beat x.C x.fuel
    coldA := cheap h.A.license play.coldA
    coldB a ha t ht := matching h.B.license h.A.license rfl rfl
      (fun v => play.coldB v a ha t ht)
    coldC a ha t ht := matching h.C.license h.slate rfl rfl
      (fun v => play.coldC v a ha t ht)
    sharpC := matching h.C.license h.small.license rfl rfl play.sharpC
  }

end

/-! ## Dispatch to real-side rendering -/

open Station Harbor Ext.Stage Radial.Stage
variable [Crew.Theory] [Display]

theorem Toll.seat {r : Hy Reel} (h : Toll p dw μ τ k P)
    (l : (p.docket k).Link 0 0 r) :
    ((p.docket k).office 0).Seal 0 r.seat (atSlice ((gate p dw μ k P).hot 10) 0) :=
  l.seal h.license.ready h.license.bedside (.zero _) fun x hx =>
    ⟨_, fun _ y => h.alpha
      (h.qualified.wide (by norm_num [levels]) 0 x hx.1 y)⟩

variable [Bell] [Aperture] [Vista] [AlmanacTables] [Muffle.Theory]
variable {i : Hy Input} {s t : Hy Bus}

omit [Pen.Press] [Pen.Chief] [Crew.Theory] [Display] in
theorem Toll.part {l : Hy (Ledger ℝ)} (h : Toll p dw μ τ k P)
    (solo : ¬p.pair) (fixed : ∀ v, τ v 0)
    (hX : Reads p.y.X i.almanac.X)
    (hp : ∀ [UIdx], p.now.print = imprint i)
    (hl : ((p.now.brochure k).ledger 0).Link l) :
    (castPart P dw μ p.pair (p.now.brochure k) (p.next.brochure k)).Link
      0 (Sweep.setup i l P) := by
  rw [h.solo solo]
  exact (h.setup .now).link hX hp hl
    (by unfold rule; split; exact fixed; exact fun _ => trivial) P

theorem Fair.prints [Brief] [Backdrop] [DawnStock] [Ell.Respond] [Morn] [Shed]
    (h : Fair p dw μ τ)
    (solo : ¬p.pair)
    (fixed : ∀ v, τ v 0)
    (menu : Ev (i.almanac.page = p.y.year.menu))
    (hX : Reads p.y.X i.almanac.X)
    (r : Reads spin i.ground.a)
    (l : Models (p.sun 0) i.sun)
    (w : Models tank (i.twinMist s))
    (hp : ∀ [UIdx], p.now.print = imprint i)
    (hi : (p.now.hiLedger 0).Link (Brief.hiLedger i t s))
    (lo : (p.now.loLedger 0).Link (Brief.loLedger i t s))
    (a : (p.docket .wide).Link 0 0 (Brief.reel i t s .wide))
    (b : (p.docket .high).Link 0 0 (Brief.reel i t s .high))
    (c : (p.docket .sharp).Link 0 0 (Brief.reel i t s .sharp)) :
    (concert p dw μ spin τ tank).Prints 0 (openDay i t s) where
  single := Bool.eq_false_iff.mpr solo
  menu := menu
  small := read_tinySize (h.A.setup .now).pos (h.A.setup .now).price hX
  spin := r
  sun := l
  tank := w
  a := h.A.part solo fixed hX hp hi
  b := h.B.part solo fixed hX hp hi
  c := h.C.part solo fixed hX hp lo
  A := h.A.seat a
  B := h.B.seat b
  C' := h.small.seat c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep
