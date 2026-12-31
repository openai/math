module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Rent.AnnuityReturns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CivicSunTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.AnnuityCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Ticks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Survey the era income

This file supplies Cash. Set up Grants for:

* morning: only stationary data;
* single packet: at initial age we use the repair as income source; later
  we use the sun (upper role) or station base metric (lower role);
* paired packet: extend the single account with a second nominal sourced
  at the pivot;
* tomorrow packet: use pinned sun (upper role) or current twin (lower role).

For later ages, the upper roles use the same lamp across the years.
At the initial-age step the lamp can change.

Cf. ADS `rell`, `rattach` for strategy. Here "era" informally refers to
configurations for a step (possibly involve two consecutive years).
Income estimates here are within configurations for one step; the
next-step switch itself is handled elsewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Rent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc Relay Station Silo

variable [Request] [Design] [Forecast] [Block]

open Terms AxK Stage Harbor

section
variable [Zoom] {g : K → Cloth K}

omit [Request] [Design] [Forecast] [Block] in
lemma Quiet.voice {k : Case} {τ} (h : Quiet g) : Voice k τ g :=
  ⟨fun _ => h, fun _ _ _ _ v x => by rw [h.const _ v]; exact (h.toric v x).time _⟩

lemma Shine.clear [Desk] [Calendar] [Bell] [AlmanacTables] {p : Province}
    (P : Pool p) (k : Case) (τ) : Shine p k τ (fun _ => .blank) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩,
    .blank P.pos.le P.coins.m.pos.le⟩

end

open T.Glide
section
variable [Aperture] [Vista] [Bell] [Early]
variable [Forecast.Ready] [T.Ridge] [Loop] [Cap]
variable [ArcTheory] [TransferTheory] [ElemTheory] [Warden.RepairTheory]

section

local instance : Desk := Dawn.desk .main
local instance : Calendar := Dawn.calendar .main
local instance : AlmanacTables := AlmanacTables.dummy

variable [AirTheory] [T.Fill.DawnHub] [Early.Echo]

omit [Forecast.Ready] in
lemma morning : Pool Province.dawn where
  toHouse := Terms.dawn
  good := T.Fill.DawnHub.holds.wholes
  coins := AirTheory.dawn.coins
  venue := rfl

lemma first (k : Case) (τ) : Grant Province.dawn 0 k τ morningPacket := by
  have start_rich : Yield Calendar.dw (Dawn.slip .main) :=
    Yield.obtainYear rfl Calendar.today
  have piv : morningPacket.pivot k = fun _ => dawnVenueK := by
    unfold Packet.pivot
    split <;> rfl
  refine {
    pool := morning
    repair := rfl
    solo := fun _ => rfl
    both := fun h => nomatch h
    index := .inl rfl
    issued := AirTheory.ticket
    hall := rfl
    song := ?blank
    seed_ok := ?seed
    cover := ?cov
  }
  case blank =>
    change Shine _ _ _ (shine ((Office.one dawn).brochure k))
    rw [Office.brochure_one]
    exact Shine.clear morning k τ
  case cov =>
    rw [piv]
    change ∃ g, _ ∧ ((Office.one dawn).brochure k).nom = color _ g ∧ _ ∧ _
    rw [Office.brochure_one]
    refine ⟨still Province.dawn, morning.reserve (start_rich.capital k),
      (fixed_color (p := Province.dawn)).symm, fun _ => rfl, ?_⟩
    intro u x
    have V := T.Fill.DawnHub.holds
    have P := (Warden.RepairTheory.law V.regular.toRegular dawnVenueK).price x (V.ticket trivial x)
    change Price (T.Fill.bill .main) _ at P
    refine P.mono ?_
    change credit (Dawn.slip .main) ≤ _
    rw [credit, Dawn.x_eq, Dawn.page_eq, T.Fill.bill]
    eprice [Lane.startWt_pos .main]
  rw [piv]
  have dy : Calendar.dw = 1 := Calendar.dw_early (by
    intro h; obtain ⟨u, hu⟩ := (h 1).exists; exact (by decide : ¬(1 : ℤ) ≤ 0) hu)
  have v := T.Fill.DawnHub.holds
  refine ⟨⟨v.width.pre_snd.mono' ?_, fun _ => v.symm, ?_, fun _ _ _ => rfl⟩,
    Quiet.voice ⟨fun _ _ => rfl, fun _ => v.toric rfl, fun _ => v.rev rfl⟩⟩
  · apply le_trans _ (start_rich.capital k)
    simp only [T.Fill.cost, ↓reduceIte, base, dy]
    eprice []
  · intro n hn x ds _ _ i j
    change |iterZ n (fun z : K × K4 => dawnVenueK z.2 - dawnVenueK z.2) x ds i j| ≤ _
    simp only [sub_self]
    rw [iterZ_const_zero, Matrix.zero_apply, abs_zero]
    exact pow_nonneg morning.pos.le _

end
end

/-! ## Main scenario -/

open Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Script]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

lemma weights : Calendar.dw = scenario.dw := by
  unfold scenario
  split
  · exact Calendar.dw_late ‹_›
  · exact Calendar.dw_early ‹_›

end

variable [Bell] [AlmanacTables]

abbrev civil [Zoom] [Desk] [Desk.Compact] [Scenario] := Era.strike (slip 0).age
abbrev night [Zoom] [Desk] [Desk.Compact] [Scenario] := Era.strike (slip 1).age

variable [Aperture] [Vista]
variable {k : Case}

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [RSky.Lamp] {y : Slip}

open RSky

lemma shine_zero (L : Lighting scenario y) {age} (later : age ≠ 0) (up : k.upper) :
    Shine Province.actual k (Era.strike age) (fun _ => Lamp.k world y 0) where
  blank lo := (lo up).elim
  fair := by rw [weights]; exact L.fixed
  time _ u t hu v T R φ := by
    rw [Era.strike, ite_eq_right later] at hu
    exact L.period t 0 0 T (T + t) R φ hu (by rw [sub_self, zero_add, add_sub_cancel_left])

lemma shine_all (L : Lighting scenario y) (up : k.upper) :
    Shine Province.actual k (Era.strike 0) (Lamp.k world y) where
  blank lo := (lo up).elim
  fair := by rw [weights]; exact L.fair
  time _ u t hu v T R φ := by
    rw [Era.strike, ite_eq_left rfl] at hu
    have h : scenario.slow ≠ 0 := Calendar.tag_slow.ne_zero
    exact L.period _ v (v + u) T (T + t) R φ hu (by
      rw [mul_add, mul_div_cancel₀ _ h, add_sub_cancel_left, add_sub_cancel_left])

end

/-! ### Sunny days and station stills -/

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

lemma sunny [Morn] [Shed] (L : Sun.Usable) (P : Pool Province.actual) :
    Source (Calendar.dw * s 650) hall venue sun where
  symm := L.symm
  width := weights.symm ▸ L.width
  drift n hn x ds ha hb i j := by
    apply (L.drift n hn x ds ha hb i j).trans
    change hall.d ^ s 798 ≤ _
    exact pow_le_pow_of_le_one P.pos.le (P.tiny.trans (by norm_num))
      ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
  fake v x hr := sun_out v x ((le_abs_self _).trans' (by
    change 6 ≤ srad x at hr
    linarith only [hr]))

omit [Bell] in
lemma station (P : Pool Province.actual) {g : Cloth K} {raw : Hy (Cloth ℝ)} {w w' r τ}
    (h : Warm w r g) (s : Reel venue hall.d g raw) (le : w ≤ w') :
    Track Province.actual k τ w' (fun _ => g) where
  toVoice := Quiet.voice ⟨fun _ _ => rfl, fun _ => h.toric, fun _ => h.rev⟩
  width := h.toUniformZ.pre_snd.mono' le
  symm _ := h.symm
  drift n hn x ds ha hb i j := (s.drift n hn x ds ha hb i j).trans
    (pow_le_pow_of_le_one P.pos.le (P.tiny.trans (by norm_num))
      ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide))))
  fake _ x hr := s.agrees x ((le_abs_self _).trans' (by
    change 6 ≤ srad x at hr
    linarith only [hr]))

lemma sun_day [Morn] [Shed] (P : Pool Province.actual) (Y : Yield Calendar.dw (slip 0))
    (L : Sun.Usable) (up : k.upper) :
    Track Province.actual k civil (salary k (slip 0)) sun where
  toSource := (sunny L P).mono (Y.wage_bounds k).1
  quiet lo := (lo up).elim
  time _ u t hu := L.shift (by
    unfold advance
    unfold civil Era.strike at hu
    split
    · rwa [ite_eq_left ‹_›] at hu
    · rw [ite_eq_right ‹_›] at hu
      rwa [zero_add])

lemma sun_night [Morn] [Shed] (P : Pool Province.actual) (Z : Yield Calendar.dw (slip 1))
    (later : (slip 1).age ≠ 0) (L : Sun.Usable) (up : k.upper) :
    Track Province.actual k night (salary k (slip 1)) (fun _ => sun 0) where
  toSource := ((sunny L P).pin 0).mono (Z.wage_bounds k).1
  quiet lo := (lo up).elim
  time _ u t hu v x := by
    rw [night, Era.strike, ite_eq_right later] at hu
    have a := L.shift (u := 0) (t := t) (by rwa [advance_zero, zero_add]) 0 x
    rwa [add_zero] at a

omit [Bell] [AlmanacTables] [Aperture] [Vista] in
lemma salary_low {y : Slip} (m : ¬k.morning) (lo : ¬k.upper) :
    salary k y = tankWidth y := by simp [salary, wage, Case.lower, m, lo]

omit [Aperture] [Vista] in
lemma turn (later : (slip 1).age ≠ 0) :
    tankWidth (slip 0) ≤ tankWidth (slip 1) ∧
    renewal.width renewal.N ≤ tankWidth (slip 1) ∧
    credit (slip 1) ≤ renewal.start - renewal.gain := by
  have tank : tankWidth (slip 1) = (slip 1).old * c 77 := ite_eq_right later
  rw [tank]
  dsimp only [tankWidth, Dial.width, renewal, Dial.renew]
  refine ⟨?_, ?_, ?_⟩
  · split <;> eprice []
  · split <;> eprice []
  · eprice []

end

open RSky

variable [Backdrop] [Lamp] [Morn] [Shed] [DawnStock] [Ell.KRespond] [Ell.Respond]
    [Cast] [Early]

/-- Income account reused across configurations. -/
structure Account [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Prop where
  pool : Pool Province.actual
  current : Edition 0 nowTicket venue
  ahead : Edition 1 nextTicket venue
  rich : Yield Calendar.dw (slip 0)
  rich' : Yield Calendar.dw (slip 1)
  later : (slip 1).age ≠ 0
  sun : Sun.Usable
  ticket : Admission
  lamps (y) : Lighting scenario y
  start (h : (slip 0).age = 0) :
    Price (credit (slip 0)) (quietWall - venue) ∧ Price (credit (slip 0)) (twinMist - venue)

lemma funded [Forecast.Ready] [FrontTheory] [SunTheory] [Lit]
    [DawnProgram] [DawnShow] [BoxOffice] [T.Fill.Entry]
    [ArcTheory] [TransferTheory] [ElemTheory] [Warden.RepairTheory]
    [T.Ridge] [Loop] [Cap] [Echo] [small.Read]
    [z : Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Account := by
  have v := T.Fill.Entry.holds
  refine {
    pool := {
      toHouse := now hl
      good := v.wholes
      coins := FrontTheory.conditions.coins
      venue := hl }
    current := FrontTheory.now
    ahead := FrontTheory.next
    rich := Yield.obtainYear hl Calendar.today
    rich' := Yield.obtainYear hl Calendar.today.next
    later := (Calendar.interlace hl Calendar.today).toSendsTo.age_ne_zero
    sun := SunTheory.main hl
    ticket := BoxOffice.ticket hl
    lamps := Lit.main hl
    start := fun h => ?_
  }
  have he := Calendar.today.early (h.symm ▸ by decide)
  constructor
  · intro x
    have P := (Warden.RepairTheory.law v.regular.toRegular venue).price x (v.ticket he x)
    apply P.mono
    rw [T.Fill.Entry.charge 0 Calendar.today h]
    eprice [(slip 0).pos]
  have ez := Scenario.zoom he
  subst z
  rw [FrontTheory.venue_dawn he hl,
    ← sub_add_sub_cancel twinMist dawnMist dawnVenueK]
  refine ((BoxOffice.premiere hl h).close.mono ?_).add (DawnShow.session.close.mono ?_)
  · eprice [(slip 0).pos]
  · have eq : slip 0 = Dawn.slip .main :=
      congrArg (fun t : Ticket => t.slip) (FrontTheory.ticket_dawn h hl)
    rw [eq, credit, Dawn.x_eq, Dawn.page_eq]
    dsimp [opening, Dial.dawn, openingYear]
    eprice [Lane.startWt_pos .main]

namespace Account
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (A : Account)
include A

lemma lane : Scenario.lane = .main := A.pool.venue

lemma now_hi [NomNow] (up : k.upper) :
    shine (nowOffice.brochure k) =
    fun _ => if (slip 0).age = 0 then .blank else Lamp.k world (slip 0) 0 := by
  rw [nowOffice.brochure_hi up]
  simp only [Office.hi, nowOffice, Silo.current, ite_eq_left A.lane]

lemma next_hi [NomNext] (up : k.upper) : shine (nextOffice.brochure k) =
    fun v => Lamp.k world (slip 1) (if (slip 0).age = 0 then v else 0) := by
  rw [nextOffice.brochure_hi up]
  simp only [Office.hi, nextOffice, Silo.ahead, ite_eq_left A.lane]

lemma shiny [NomNow] : Shine Province.actual k civil (shine (nowOffice.brochure k)) := by
  by_cases up : k.upper
  · rw [A.now_hi up]
    split
    · exact .clear A.pool _ _
    · exact shine_zero (A.lamps _) ‹_› up
  rw [nowOffice.brochure_lo (Bool.eq_false_iff.mpr up)]
  exact .clear A.pool _ _

lemma extra [NomNext] :
    Shine Province.actual k civil (shine (nextOffice.brochure k)) := by
  by_cases up : k.upper
  · rw [A.next_hi up]
    split
    · next h =>
        rw [civil, h]
        exact shine_all (A.lamps _) up
    · exact shine_zero (A.lamps _) ‹_› up
  rw [nextOffice.brochure_lo (Bool.eq_false_iff.mpr up)]
  exact .clear A.pool _ _

lemma bonus [NomNow] [NomNext] (m : ¬k.morning) :
    Bonus Province.actual k civil (nowOffice.brochure k)
      (nextOffice.brochure k) (singlePacket.pivot k) where
  issued := A.ahead
  index := .inr rfl
  hall := rfl
  song := A.extra
  later := m
  blend := by
    change (slip 0).age ≠ 0 → _
    intro h v
    by_cases up : k.upper
    · rw [A.now_hi up, A.next_hi up]
      simp only [ite_eq_right h]
      exact congrFun ((A.lamps (slip 0)).indep (slip 1)) 0
    rw [nowOffice.brochure_lo (Bool.eq_false_iff.mpr up),
      nextOffice.brochure_lo (Bool.eq_false_iff.mpr up)]
    rfl
  shape := by
    unfold Packet.pivot
    split
    · rw [nextOffice.brochure_hi ‹_›]
      rfl
    · rw [nextOffice.brochure_lo (Bool.eq_false_iff.mpr ‹_›)]
      rfl

lemma rerun [NomNext] :
    Shine Province.actual k night (shine ((nextOffice.pin 0).brochure k)) := by
  have pin : shine ((nextOffice.pin 0).brochure k) =
      fun _ => shine (nextOffice.brochure k) 0 := by
    funext v
    exact congrArg (fun l : Ledger K => l.graze) (nextOffice.brochure_pin 0 k v)
  rw [pin]
  by_cases up : k.upper
  · rw [A.next_hi up]
    simp only [ite_self]
    exact shine_zero (A.lamps _) A.later up
  rw [nextOffice.brochure_lo (Bool.eq_false_iff.mpr up)]
  exact .clear A.pool _ _

section
variable [NomNow]

lemma seed (m : ¬k.morning) :
    Track Province.actual k civil (salary k (slip 0)) (singlePacket.pivot k) := by
  unfold Packet.pivot
  split
  · exact sun_day A.pool A.rich A.sun ‹_›
  · rw [salary_low m ‹_›]
    exact station A.pool A.ticket.twin A.ticket.twinReel le_rfl

lemma entry_price (h : (slip 0).age = 0) :
    Price (credit (slip 0)) (still Province.actual - singlePacket.pivot k) := by
  intro u
  change Price _ (quietWall - singlePacket.pivot k u)
  rw [← sub_sub_sub_cancel_right quietWall _ venue]
  apply (A.start h).1.sub
  unfold Packet.pivot
  split
  · intro x
    exact (A.sun.early h u x).mono (by eprice [(slip 0).pos])
  · exact (A.start h).2

variable [Warden.Archive] [Warden.Now]

lemma harvest (m : ¬k.morning) :
    Income Province.actual 0 k civil (nowOffice.brochure k) (singlePacket.pivot k) where
  pool := A.pool
  issued := A.current
  index := .inl rfl
  hall := rfl
  song := A.shiny
  seed_ok := A.seed m
  cover := by
    by_cases h : (slip 0).age = 0
    · refine ⟨still Province.actual, A.pool.reserve (A.rich.capital k), ?_, fun _ => rfl,
        A.entry_price h⟩
      rw [fixed_color, nowOffice_first h, Office.brochure_one]
      funext v
      exact Warden.Now.zero h v
    by_cases up : k.upper
    · refine ⟨singlePacket.pivot k, A.seed m, ?_, (fun e => (m e).elim), ?_⟩
      · rw [nowOffice.brochure_hi up, Packet.pivot, ite_eq_left up]
        funext v
        simp only [Office.hi, nowOffice, Brochure.nom, ite_eq_right h]
        rfl
      · rw [sub_self]
        exact Price.zero
    · refine ⟨fun _ => baseMist, station A.pool A.ticket.base A.ticket.baseReel
        (salary_low m up).ge, ?_, (fun e => (m e).elim), ?_⟩
      · rw [nowOffice.brochure_lo (Bool.eq_false_iff.mpr up)]
        funext v
        simp only [Office.lo, nowOffice, Brochure.nom, ite_eq_right h]
        rfl
      · rw [Packet.pivot, ite_eq_right up]
        intro v
        change Price (credit (slip 0)) (baseMist - twinMist)
        exact A.ticket.close.mono (by eprice [(slip 0).pos])

lemma single (m : ¬k.morning) :
    Grant Province.actual 0 k civil singlePacket where
  toIncome := A.harvest m
  repair := rfl
  solo _ := rfl
  both h := nomatch h

lemma double [NomNext] (m : ¬k.morning) :
    Grant Province.actual 0 k civil doublePacket where
  toIncome := A.harvest m
  repair := rfl
  solo h := (h rfl).elim
  both _ := ⟨rfl, A.bonus m⟩

end

lemma last [NomNext] [NewStock] [Programmer] [Screening] (m : ¬k.morning) :
    Grant Province.actual 1 k night tomorrowPacket := by
  refine {
    pool := A.pool
    issued := A.ahead
    index := .inr rfl
    hall := rfl
    song := A.rerun
    repair := rfl
    solo := fun _ => rfl
    both := fun h => nomatch h
    seed_ok := ?seed
    cover := ?cover
  }
  case seed =>
    unfold Packet.pivot
    split
    · exact sun_night A.pool A.rich' A.later A.sun ‹_›
    · rw [salary_low m ‹_›]
      exact station A.pool (Screening.session A.lane).toWarm
        (Screening.reel A.lane) (turn A.later).2.1
  case cover =>
    rw [Packet.pivot]
    split
    · refine ⟨tomorrowPacket.sun, sun_night A.pool A.rich' A.later A.sun ‹_›, ?_,
        fun e => (m e).elim, ?_⟩
      · change ((nextOffice.pin 0).brochure k).nom = _
        rw [Office.brochure_hi _ ‹_›]
        rfl
      · rw [sub_self]
        exact Price.zero
    · rw [salary_low m ‹_›]
      refine ⟨fun _ => twinMist, station A.pool A.ticket.twin A.ticket.twinReel (turn A.later).1,
        ?_, fun e => (m e).elim, ?_⟩
      · change ((nextOffice.pin 0).brochure k).nom = _
        rw [Office.brochure_lo _ (Bool.eq_false_iff.mpr ‹_›)]
        rfl
      · intro v
        change Price (credit (slip 1)) (twinMist - newMist)
        rw [← neg_sub]
        exact (Screening.session A.lane).close.neg.mono (turn A.later).2.2

end Account

end

/-! ## The coins -/

section
open ZoomCalc Relay Terms Stage Silo Station Crown
open T.Glide

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [D.Geo.Widget] [Press] [T.Disk.Engine] [Inset]

section
variable [Zoom] [Desk] [Calendar] [AlmanacTables]
variable {p : Province} {i : ℤ} {k : Case} {τ : K → K → Prop} {a : Packet}

variable [Desk.Compact] [Forecast.Ready]
variable [Warden.DriftTheory] [Warden.LowTheory]

lemma Grant.cash (h : Grant p i k τ a) : a.Cash k i p τ := by
  have office (st : Stand) :
      YearOK p k τ a.y (a.yearIndex i st) (a.brochure k st) := by
    cases st
    · exact h.rear
    · exact h.front
  have station {g} (q : Quiet g) : Packet.Stationary g := ⟨q.const, q.toric, q.rev⟩
  have hall : a.hall = p.hall := h.hall
  exact {
    solvent x := by
      have t := h.bedside.trusted h.fit (by rw [sub_self]; exact Price.zero)
      have pr := (h.anchors (g₀ := (a.docket k).pivot) (by rw [sub_self]; exact Price.zero)).1
      have hf : Healthy ((a.docket k).nom .now x) := h.pool.health h.front.event.taut x.1 x.2
      exact hf.transfer (t.symm x) ((pr x).high (by eprice [a.y.year.pos]))
    level_time := by rw [hall]; exact h.pool.level_time
    level_rot := by rw [hall]; exact h.pool.level_rot
    level_rev := by rw [hall]; exact h.pool.level_rev
    steady := by rw [h.repair]; exact station h.pool.fixed
    nom_still u s := station ((office s).voice.quiet u)
    blank u s := (office s).song.blank u
    pivot_still u := station (h.seed_ok.quiet u)
    nom_time u s := (office s).voice.time u
    pivot_time := h.seed_ok.time
    graze_time u s := (office s).song.time u
    valid := h.roster
    bedside := h.bedside
    fit := h.fit
    solo := h.solo
    ensemble := {
      y := h.front.event
      z := h.rear.event
      solo := by
        intro hp
        have no : ¬a.pair := by simpa [Packet.ensemble] using hp
        simp only [Packet.ensemble, Packet.bill, Packet.yearIndex, ite_eq_right no, h.same no]
      pair := by
        intro hp
        obtain ⟨e, d⟩ := h.both hp
        exact ⟨e, ite_eq_left hp, h.toIncome.change e d⟩ }
    roomy s := (office s).roomy
    loan := h.yield.loan k
    charge := h.yield.charged k
    alpha := h.alpha
    wall := h.wall_width }

end

variable [Forecast.Ready] [ArcTheory] [TransferTheory] [ElemTheory]
    [Warden.DriftTheory] [Warden.LowTheory] [Warden.RepairTheory]
variable [Early] [T.Ridge] [Loop] [Cap]

theorem morning_cash [AirTheory] [T.Fill.DawnHub] [Early.Echo] : FirstCoin where
  cash := by
    let := Dawn.desk .main
    let := Dawn.calendar .main
    let := AlmanacTables.dummy
    exact fun _ _ => (first _ _).cash

variable [Script] [Cast] [AlmanacTables] [RSky.Lamp] [Harbor.Morn] [Harbor.Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond] [Ell.Respond] [DawnProgram]
variable [FrontTheory] [SunTheory] [RSky.Lit] [DawnShow] [BoxOffice]
variable [T.Fill.Entry] [Echo] [small.Read]
attribute [local instance] Scenario.calendar

section
variable [NomNow] [Warden.Archive] [Warden.Now]

theorem current_cash : SingleCoin where
  cash hl _ hk := ((funded hl).single (Bool.eq_false_iff.mp hk.1)).cash

theorem pair_cash [NomNext] : PairCoin where
  cash hl _ hk := ((funded hl).double (hk.elim (fun r => Bool.eq_false_iff.mp r.1)
    (fun r => by rw [r.1]; decide))).cash

end

theorem next_cash [NomNext] [NewStock] [Programmer] [Screening] : LastCoin where
  cash hl _ hk := ((funded hl).last (Bool.eq_false_iff.mp hk.1)).cash

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Rent.morning_cash
  SmoothBranching.ADS.Ext.Room.Rent.current_cash
  SmoothBranching.ADS.Ext.Room.Rent.pair_cash
  SmoothBranching.ADS.Ext.Room.Rent.next_cash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Rent
