module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Keeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Banks.Banks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Ticks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Earnings at an effective station

See ADS `rell`, `rattach`: through-wall effective sessions, including years.
Each session uses the elliptic station solve; its local equilibrium uses a
blended load. We will need to read it as an equilibrium for a specific
ordinary-packet program in each case (without blending). Here are the prices
and accuracy sought, as well as metric standing and warmth. They include
earnings through all the through-wall layers, and extra prices with a
reservation for later use at the pole.

* `DawnResult`: dawn session with reservation.
* `Stationed`: equilibrium certificate used for year-to-year passes.
* `MatineeTerms`, `ReturnTerms`: what we will supply to
  activate the solves and issue those earnings.
* `first_year`: initial transition.
* `impression`: test used to archive the equilibrium; read at
  a different world/zoom scale from when written.
* `Wager`: supplying the reservation with the aid of waste clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith
open Ultra ZoomCalc Radial Crew Station

variable [Request] [Design] [Forecast] [Block]

/-- Earnings target on a rung of the dawn session. For `j < 9` we are buying
through layer `j`; on rung 9 the schedule ladder ends. -/
def claim (j : Year.Rank) : ℝ :=
  if j = 9 then opening.goal else Station.stop openingYear j

/-- Price of approach to the pivot for `dawnMist`. -/
abbrev entry : ℝ :=
  openingYear.f * openingYear.menu.v 234.25

section
variable [Zoom]

/-- Dawn earns against a particular agency, thus also giving compatibility
through rungs where the reservation remains available. The equilibrium can
be read against the effective density or the resulting source plus load.
In particular where there is **no** outstanding reservation and **no**
agency load through a price, the resulting source too will be absent up to
that price. -/
structure DawnResult (a : Agency) (R : Reservation)
    (region : Year.Rank → Set Point) (P : Roger)
    (g₀ S g : Cloth K) : Prop where
  standing : a.Standing (static g)
  warm : Warm (2 * opening.first) P g
  close : Price entry (g - g₀)
  off (x) : x ∉ R.ribbon opening.N → R.nominal x = 0

  earns (j) (hj : j ≤ 9) (x : Point) (hx : x ∈ region j) (hr : x ∈ shell 0.36)
      (p) (hp : p ≤ claim j)
      (hrib : x ∈ R.ribbon opening.N → p ≤ R.fee + 8 * opening.gain) (v) :
    Price p (a.eff (static g) (v,x) + R.nominal x)

  earns_load (j) (hj : j ≤ 9) (x : Point) (hx : x ∈ region j)
      (p) (hp : p ≤ claim j)
      (hrib : x ∈ R.ribbon opening.N → p ≤ R.fee + 8 * opening.gain) (v) :
    Price p (S x + a.load (static g) (v,x) + R.nominal x)

/-- An equilibrium through a price (used on renewal). We keep this free of
references to the session and price bookkeeping such as dials. -/
structure Stationed (a : Agency) (U : Set Point) (radius : K) (w p : ℝ)
    (P : Roger) (g : Cloth K) : Prop where
  standing : a.Standing (static g)
  warm : Warm w P g
  earns (x : Point) (hx : x ∈ U) (hr : x ∈ shell radius) (v) :
    Price p (a.eff (static g) (v,x))

namespace DawnResult

variable {a : Agency} {R : Reservation} {region : Year.Rank → Set Point} {P : Roger}
    {g₀ S g : Cloth K}

theorem earns_off (h : DawnResult a R region P g₀ S g)
    {j} (hj : j ≤ 9) {x} (hx : x ∈ region j) (hr : x ∈ shell 0.36)
    (off : x ∉ R.ribbon opening.N) (v) :
    Price (claim j) (a.eff (static g) (v,x)) := by
  simpa only [h.off x off, add_zero] using h.earns _ hj _ hx hr _ le_rfl (fun he => (off he).elim) v

theorem awake_of_cheap (h : DawnResult a R region P g₀ S g)
    {j} (hj : j ≤ 9) {x} (hx : x ∈ region j) (off : x ∉ R.ribbon opening.N) {v}
    (hload : Price (claim j) (a.load (static g) (v,x))) :
    Price (claim j) (S x) := by
  have ht := h.earns_load _ hj _ hx _ le_rfl (fun he => (off he).elim) v
  rw [h.off x off, add_zero] at ht
  simpa only [add_sub_cancel_right] using ht.sub hload

end DawnResult

/-! ## Reading a session -/

section
omit [Block]
variable {k : Keeper} {d : Dial} {A : Arena} {R : Reservation}
    {g₀ S g : Cloth K} {G : Ground K} {lam : K}

theorem session_eff (fin : Session d A g₀ G lam k.load R S g)
    (earn : k.Earned d g lam)
    {i} (hi : i ≤ d.N) {x} (hx : x ∈ A.deep i) (hr : x ∈ shell 0.36)
    {p} (hg : p ≤ d.goal) (he : p ≤ d.goal + 10 * d.gain)
    (ha : p ≤ d.ask i - 2*d.gain)
    (hrib : x ∈ R.ribbon d.N → p ≤ R.fee + 8*d.gain)
    (v : K) :
    Price p (k.base.eff (static g) (v,x) + R.nominal x) := by
  have h₁ := fin.ledger _ hi _ hx _ ha hrib
  have h₂ := (fin.ein_sub x hr).mono hg
  have h₃ := (earn.effective v).mono he x
  convert (h₃.add h₂).add h₁ using 1
  simp only [Pi.add_apply, Pi.sub_apply, slice]
  abel

theorem session_load (fin : Session d A g₀ G lam k.load R S g)
    (earn : k.Earned d g lam)
    {i} (hi : i ≤ d.N) {x} (hx : x ∈ A.deep i)
    {p} (hg : p ≤ d.y.crewCut) (ha : p ≤ d.ask i - 2*d.gain)
    (hrib : x ∈ R.ribbon d.N → p ≤ R.fee + 8*d.gain)
    (v : K) :
    Price p (S x + k.base.load (static g) (v,x) + R.nominal x) := by
  have h₁ := fin.ledger _ hi _ hx _ ha hrib
  have h₂ := (earn.agrees v).mono hg x
  convert h₂.add h₁ using 1
  simp only [Pi.sub_apply, slice]
  abel

theorem reserved_off (r : Reserved d A g₀ R)
    {x} (hx : x ∉ R.ribbon d.N) :
    R.nominal x = 0 := by
  have inc (i) (hi : i ≤ d.N) : R.ribbon 0 ⊆ R.ribbon i := by
    induction i with
    | zero => exact Set.Subset.rfl
    | succ i ih => exact (ih <| Nat.le_of_succ_le hi).trans (r.expands i hi)
  by_contra h
  exact hx (inc _ le_rfl (r.support h))

end

omit [Request] [Design] [Forecast] [Block] in
theorem warm_weaken {a b : ℝ} {P Q : Roger} {g : Cloth K}
    (h : Warm a P g) (hab : a ≤ b) (hP : Q ⊆ P) :
    Warm b Q g :=
  { h with
    hol := fun x _ arc maps => h.hol x arc (fun _ ht => disc_anti hab (maps ht))
    watches := fun c hc => h.watches c (hP hc) }

/-! ## Comparing across agencies -/

section
omit [Block]
variable {a b : Agency} {g f : Cloth K} {p q : ℝ} {x : Point} {v : K}

theorem eff_price
    (hb : Price p (b.load (static g) (v,x) - a.load (static f) (v,x)))
    (he : Price p (Station.ein b.lam g x - Station.ein a.lam f x)) :
    Price p (b.eff (static g) (v,x) - a.eff (static f) (v,x)) := by
  change Price p
    ((b.eff (static g) _ - Station.ein b.lam g x) - (a.eff (static f) _ - Station.ein a.lam f x))
    at hb
  convert hb.add he using 1
  abel

theorem eff_eq_price (hl : a.lam = b.lam)
    (hb : Price p (b.load (static g) (v,x) - a.load (static g) (v,x))) :
    Price p (b.eff (static g) (v,x) - a.eff (static g) (v,x)) := by
  apply eff_price hb
  rw [hl, sub_self]; exact Price.zero

omit [Request] [Design] [Forecast] in
theorem vacuum_price [Pavilion] {w : ℝ} (hw : 0 ≤ w) {P : Roger}
    (hf : Warm w P f) (hg : Warm w P g)
    (h : Price p (g - f)) {lam : K} (hl : Price 0 lam) :
    Price (p - 2*w) (Station.ein lam g - Station.ein lam f) := by
  intro x
  have ht {m : Cloth K} (hm : Warm w P m) :
      Hol m (disc w x) ∧ ∀ y ∈ disc w x, Price 0 (m y) ∧ Low 0 (m y).det :=
    ⟨hm.hol x, fun y _ => ⟨hm.bound y, (hm.det_price y).low⟩⟩
  exact (disc_compare (bg := f) (g := g) (f := f) hw (x := x)
    (by rintro m (rfl|rfl|rfl) <;> apply ht <;> assumption)
    (fun y _ => h y)).2.2.2.2 lam hl

theorem cross_same {gain : ℝ} (ha : a.Standing (static g)) (hb : b.Standing (static g))
    {U} (hx : x ∈ U) (hc : a.Cross b v v U p gain) :
    Price p (a.load (static g) (v,x) - b.load (static g) (v,x)) := by
  have h := hc (p := p-gain) ha hb (fun y _ => by rw [sub_self]; exact Price.zero) x hx
  rwa [sub_add_cancel, min_self] at h

end

end

/-! ## Billing -/

open Ext.Stage Radial.Stage Silo Ell

section
omit [Block]

theorem keeper_range {d : Dial} (h : d.Armed) : Keeper.Range d where
  width i hi := ⟨(h.width_pos i).le, (h.width_hi hi).le.trans (by eprice [d.y.pos])⟩
  start := le_trans (by eprice [d.y.pos]) h.start_lo
  goal := h.goal_hi

theorem through_crew {d : Dial} (h : d.Armed) : d.goal ≤ d.y.crewCut :=
  le_trans h.goal_hi (by eprice [d.y.pos])

theorem final_margin {d : Dial} (h : d.Armed) : d.goal ≤ d.ask d.N - 2*d.gain := by
  rw [h.ask_N]
  rarith [d.gain_pos]

end

theorem opening_armed : opening.Armed := Dial.dawn_armed _

theorem claim_bound (j : Year.Rank) : claim j ≤ opening.goal := by
  unfold claim
  split
  · exact le_rfl
  · exact (stop_summit _ j).le

theorem pay_date (j : Year.Rank) (hj : j ≤ 9) :
    ∃ i ≤ opening.N, opening.stage i = j ∧ claim j ≤ opening.ask i - 2 * opening.gain := by
  rcases hj.lt_or_eq with hj | rfl
  · obtain ⟨i, hi, h, _, ask⟩ := Dial.dawn_rung openingYear hj
    refine ⟨i, hi.le, h, ?_⟩
    rw [claim, ite_eq_right hj.ne]
    rarith [ask, opening.gain_pos]
  · exact ⟨_, le_rfl, Dial.dawn_stage_N _, (claim_bound _).trans (final_margin opening_armed)⟩

/-! ## Licensing the opening -/

section
variable [Backdrop] [Vista]

/-- Standing contracts for both ordinary and sharp operators, with a
terrain satisfying coverage and recovery. The rung schedule recovers
all required earnings independent of early stopping details. -/
structure MatineeTerms (k : Keeper) (A : Arena) (R : Reservation)
    (region : Year.Rank → Set Point) : Prop where
  hired : k.Hired opening A dawnVenueK 0
  terrain : Terrain opening A dawnGroundK.h dawnGround clearance clearanceFee
  reserved : Reserved opening A dawnVenueK R
  watches : Watches (A.probe 0) dawnGroundK dawnGroundK.S
  admit : ∀ i ≤ opening.N, region (opening.stage i) ⊆ A.deep i
  fresh : ∀ x ∈ A.deep 0, dawnGroundK.S x = 0

namespace MatineeTerms

variable [KeeperTheory] {k : Keeper} {A : Arena} {R : Reservation}
    {region : Year.Rank → Set Point}

theorem booking [Respond] [BackdropFit] (h : MatineeTerms k A R region) :
    Booking opening ⟨A, k.load, R⟩ dawnGround clearance clearanceFee
      dawnVenueK 0 dawnGroundK.S where
  rules := (service h.hired).rules
  terrain := h.terrain
  watches := h.watches
  entry x hx _ := by
    change Price _ (_ + k.load _ x)
    rw [h.fresh x hx, zero_add]
    have hseed : Eligible opening A dawnVenueK 0 dawnVenueK := by
      have hw : clearanceFee ≤ opening.width 0 := by
        rw [Dial.width_zero]
        dsimp only [clearanceFee, opening, Dial.dawn, openingYear]
        eprice [Lane.startWt_pos .main]
      exact { warm_weaken BackdropFit.isOpen.warm hw (Set.empty_subset _) with
        watches := h.watches.venue
        close := by rw [sub_self]; exact Price.zero }
    have e := (service h.hired).earns (Nat.zero_le _) hseed
    have ha := (e.agrees 0) x
    have hb := h.hired.base.bound e.standing (0,x)
    rw [h.hired.base_year] at hb
    have h₁ : opening.start ≤ opening.y.crewFund := by
      dsimp [opening, Dial.dawn]; eprice [openingYear.pos]
    have h₂ := opening_armed.ordered.trans (through_crew opening_armed)
    change Price _ (_ - k.load _ x) at ha
    convert (hb.mono h₁).sub (ha.mono h₂) using 1
    dsimp [slice]
    rw [sub_sub_cancel]

theorem earnings {S g : Cloth K} (h : MatineeTerms k A R region)
    (s : Session opening A dawnVenueK dawnGroundK 0 k.load R S g) :
    DawnResult k.base R region (A.probe opening.N) dawnVenueK S g := by
  have e := (service h.hired).earns le_rfl s.toEligible
  refine
    { standing := e.standing
      warm := warm_weaken s.toWarm (opening_armed.width_lt_twice (Nat.le_succ _)).le .rfl
      close := s.close.mono ?_
      off := fun _ => reserved_off h.reserved
      earns := ?_
      earns_load := ?_ }
  · dsimp [entry, opening, Dial.dawn]
    eprice [openingYear.pos]
  · intro j hj x hx hr p hp hrib v
    obtain ⟨i, hi, rfl, hi'⟩ := pay_date _ hj
    have hpg := hp.trans (claim_bound _)
    exact session_eff s e hi (h.admit i hi hx) hr hpg
      (by rarith [hpg, opening.gain_pos]) (hp.trans hi') hrib v
  · intro j hj x hx p hp hrib v
    obtain ⟨i, hi, rfl, hi'⟩ := pay_date _ hj
    exact session_load s e hi (h.admit i hi hx)
      (hp.trans ((claim_bound _).trans (through_crew opening_armed))) (hp.trans hi') hrib v

end MatineeTerms
end

/-! ## Renewal

Here equilibrium uses a program for the **pair**, while both the
input certificate (archived) and the output certificate (to archive)
are for single years. Entry uses the old year alone at old prices,
including in the inaugural year. Exit crosses at very high
(new-year) prices on its smaller region.
-/

section
variable [Backdrop] [Vista] [Script] [Cast] [DawnStock] [Bell] [AlmanacTables]
  [KRespond] [Aperture] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
open Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

section
omit [Backdrop] [Vista] [Cast] [DawnStock] [KRespond] [Aperture] [Hand]
theorem renewal_armed : renewal.Armed := Dial.renew_armed

abbrev arrival : ℝ := 100 * renewal.y.farPay
abbrev closer : ℝ := 39 * renewal.y.farPay
abbrev returnPay : ℝ := 300 * (slip 1).year.farPay

theorem tank_le : tankWidth (slip 0) ≤ renewal.first := by
  dsimp only [renewal, Dial.renew, tankWidth]
  split <;> eprice []

theorem bill_closer : closer ≤ renewal.start - renewal.gain := by
  dsimp [closer, renewal, Dial.renew]
  eprice []

theorem bill_entry : renewal.start ≤ arrival ∧ renewal.start ≤ 80 * renewal.y.farPay := by
  dsimp [arrival, renewal, Dial.renew]
  constructor <;> eprice []

end
/-- The two regions: `outer` entering, and `inner` slightly smaller. -/
structure ReturnTerms (k : Keeper) (A : Arena) (outer inner : Set Point) : Prop where
  hired : k.Hired renewal A twinMist hall.lam
  terrain : Terrain renewal A ground.h point.ground worldClearance worldFee
  noneLate : Desk.Late → A.probe 0 = ∅
  watches : Watches (A.probe 0) ground film.twin
  readDeep : A.deep 0 ⊆ outer
  writeDeep : inner ⊆ A.deep renewal.N
  wick : ∀ x ∈ shell 0.35, AxK.srad x ≤ 2.881 → x ∈ inner
  cheap : k.base.Cheap {x | AxK.srad x.2 ≤ 2.881} renewal.goal

namespace ReturnTerms

variable {k : Keeper} {A : Arena} {outer inner : Set Point}

/-- Erase the second-year waves at ingress. -/
structure ReadsEntry (k : Keeper) (A : Arena) (outer : Set Point) (a : Agency) : Prop where
  arrives : Stationed a outer 0.35 (tankWidth (slip 0)) arrival (A.probe 0) twinMist
  lam : k.base.lam = a.lam
  crosses : ∃ gain p, arrival ≤ p ∧ k.base.Cross a 0 0 Set.univ p gain

theorem booking [KeeperTheory] [Programmer] [Respond] {a : Agency}
    (h : ReturnTerms k A outer inner)
    (his : Programmer.program = ⟨A, k.load, .blank renewal.goal⟩)
    (hread : ReadsEntry k A outer a) (hstart : Admission) :
    ReturnBooking := by
  have S := service h.hired
  constructor
  · rw [his]
    refine ⟨S.rules, h.terrain, h.watches, ?_⟩
    have e := S.earns (g := twinMist) (Nat.zero_le _) <|
      ⟨warm_weaken hread.arrives.warm (tank_le.trans (renewal.first_le_width 0)) .rfl,
        by rw [sub_self]; exact Price.zero⟩
    intro x hx hr
    have h₁ := (hread.arrives.earns x (h.readDeep hx) hr 0).mono bill_entry.1
    obtain ⟨_, _, hp, hc⟩ := hread.crosses
    have h₂ := (eff_eq_price hread.lam.symm
      (cross_same e.standing hread.arrives.standing (Set.mem_univ x) hc)).mono (bill_entry.1.trans hp)
    have hg := renewal_armed.ordered
    have h₃ := ((e.effective 0) x).mono (show renewal.start ≤ _ by rarith [hg, renewal.gain_pos])
    have hx' : x ∈ shell 0.36 := le_trans hr (by norm_num)
    have h₄ := (hstart.clear.ein_sub x hx').mono bill_entry.2
    convert (((h₂.add h₁).sub h₃).sub h₄) using 1
    simp only [Pi.sub_apply, Pi.add_apply, slice]
    abel
  · rw [his]; exact h.noneLate
  · rw [his]
  · rw [his]
    intro g hg x hr hx
    refine ⟨h.writeDeep (h.wick x hr hx), ?_⟩
    have e := S.earns le_rfl hg
    have h₁ := ((e.agrees 0) x).mono (through_crew renewal_armed)
    have h₂ := h.cheap e.standing (0,x) hx
    convert h₂.sub h₁ using 1
    rw [Pi.sub_apply]
    dsimp [slice]
    rw [sub_sub_cancel]

theorem earnings [KeeperTheory] {S g}
    (h : ReturnTerms k A outer inner)
    (s : Session renewal A twinMist ground hall.lam k.load (.blank renewal.goal) S g) :
    Stationed k.base inner 0.36 (2 * renewal.first) renewal.goal (A.probe renewal.N) g := by
  have e := (service h.hired).earns le_rfl s.toEligible
  refine ⟨e.standing, warm_weaken s.toWarm (renewal_armed.width_lt_twice (Nat.le_succ _)).le .rfl, ?_⟩
  intro x hx hr v
  rw [← add_zero (k.base.eff _ _)]
  exact session_eff s e le_rfl (h.writeDeep hx) hr le_rfl (by rarith [renewal.gain_pos])
    (final_margin renewal_armed) (fun he => he.elim) v

end ReturnTerms
end

omit [Block] in
theorem standing_of_pivot [Zoom] [KeeperTheory] {a : Agency} {w P g}
    (hg : Warm w P g) (hw : w ≤ a.y.crewWidth) (hp : a.pivot = static g) :
    a.Standing (static g) :=
  ⟨fit_static (warm_weaken hg hw .rfl), by rw [hp, sub_self]; exact Price.zero⟩

section
variable [Script] [Bell] [AlmanacTables] [Zoom] [Desk] [Desk.Compact] [Scenario]
attribute [local instance] Scenario.calendar
open Calendar (slip)

theorem tank_small : tankWidth (slip 0) ≤ (slip 0).year.crewWidth := by
  apply tank_le.trans
  apply le_trans (renewal.first_le_width 0)
  exact ((keeper_range renewal_armed).width 0 (Nat.zero_le _)).2

theorem tank_ahead : 2 * renewal.first ≤ tankWidth (slip 1) := by
  dsimp [renewal, Dial.renew, tankWidth]
  split <;> split <;> eprice []

theorem tank_ahead_small : tankWidth (slip 1) ≤ (slip 1).year.crewWidth := by
  dsimp [tankWidth]
  split <;> eprice []

theorem wrap [KeeperTheory] {a b : Agency} {U V : Set Point} {g P}
    (h : Stationed a U 0.36 (2 * renewal.first) renewal.goal P g)
    (hy : b.y = (slip 1).year)
    (hl : a.lam = b.lam)
    (hp : b.pivot = static g)
    (he : V ⊆ U)
    (hcross : ∀ x ∈ V, ∀ v, ∃ U' gain top, x ∈ U' ∧ returnPay ≤ top ∧ a.Cross b v v U' top gain) :
    Stationed b V 0.36 (tankWidth (slip 1)) returnPay ∅ g := by
  have warm := warm_weaken h.warm tank_ahead (Set.empty_subset _)
  have stand := standing_of_pivot warm (by rw [hy]; exact tank_ahead_small) hp
  refine ⟨stand, warm, ?_⟩
  intro x hx hr v
  obtain ⟨_, _, _, hx', le, cross⟩ := hcross x hx v
  have h₁ := eff_eq_price hl.symm (cross_same h.standing stand hx' cross)
  have h₂ : returnPay ≤ renewal.goal := by
    dsimp [returnPay, renewal, Dial.renew]; eprice []
  simpa only [sub_sub_cancel] using ((h.earns x (he hx) hr v).mono h₂).sub (h₁.mono le)
end

/-! ## First-year entry

From the ladder to the year-to-year station. Cross between different
through-wall operations, erasing cells, here at a high price. The metric
itself changes in making this pass; accordingly use a quantitative
comparison on the bare equation also.
-/

theorem claim_nine : claim 9 = opening.goal :=
  ite_eq_left rfl

section
variable [Backdrop] [Vista] [Script] [Cast] [DawnStock] [Bell] [AlmanacTables]
  [KRespond] [Aperture] [DawnProgram] [Desk] [Desk.Compact] [Scenario] [Hand]
open Stage.Scenario
attribute [local instance] Scenario.calendar
open Calendar (slip)

theorem first_year [Pavilion] [KeeperTheory]
    {a b : Agency} {R region} {X : Set Point} {P : Roger}
    (hdawn : DawnResult a R region (DawnProgram.prog.arena.probe opening.N)
      dawnVenueK dawnS dawnMist)
    (hp : Premiere)
    (hy : renewal.y = openingYear)
    (hby : b.y = (slip 0).year)
    (hpiv : b.pivot = static twinMist)
    (hl : a.lam = b.lam)
    (hl0 : Price 0 a.lam)
    (hreg : X ⊆ region 9)
    (hoff : Disjoint X (R.ribbon opening.N))
    (hprobe : P ⊆ DawnProgram.prog.arena.probe opening.N)
    (hcross : ∀ x ∈ X, ∀ v, ∃ U gain top, x ∈ U ∧ 0 ≤ gain ∧ arrival ≤ top ∧ a.Cross b v v U top gain) :
    Stationed b X 0.35 (tankWidth (slip 0)) arrival P twinMist := by
  have stand := standing_of_pivot hp.warm (by rw [hby]; exact tank_small) hpiv
  refine ⟨stand, warm_weaken hp.warm le_rfl hprobe, ?_⟩
  intro x hx hr v
  have hd := hdawn.earns_off (j := 9) le_rfl (hreg hx) (le_trans hr (by norm_num))
    (Set.disjoint_left.mp hoff hx) v
  have hclaim : arrival ≤ claim 9 := by
    rw [claim_nine, arrival, hy]
    dsimp [opening, Dial.dawn]
    eprice [openingYear.pos]
  suffices h : Price arrival (a.eff (static dawnMist) (v,x) - b.eff (static twinMist) (v,x)) by
    simpa only [sub_sub_cancel] using (hd.mono hclaim).sub h
  have w0 : 0 ≤ renewal.y.crewWidth := by eprice [renewal.y.pos]
  have hw : 2 * opening.first ≤ renewal.y.crewWidth := by
    rw [hy]
    dsimp [opening, Dial.dawn]
    eprice [openingYear.pos]
  have hroom : arrival ≤ 10^6 * renewal.y.farPay - 2 * renewal.y.crewWidth := by
    unfold arrival; eprice [renewal.y.pos]
  have hclose : Price (10^6 * renewal.y.farPay) (dawnMist - twinMist) := by
    simpa only [neg_sub] using! hp.close.neg
  apply eff_price
  · obtain ⟨U, gain, top, hx', hg, ht, hc⟩ := hcross x hx v
    exact (hc hdawn.standing stand (fun y _ => hclose y) x hx').mono
      (le_min ht (by rarith [hg, hroom, w0]))
  · rw [← hl]
    exact ((vacuum_price w0 (warm_weaken hp.warm tank_small .rfl)
      (warm_weaken hdawn.warm hw .rfl) hclose hl0) x).mono hroom

end

/-! ## Station archives

Archive a test on real data to be used on the following page. It
checks the price of the effective density through a band. With no
spectator present on the real page, read the agency at one spectator
and rotate. Only test for times close to zero.
-/

def impression (X : Set (V 4)) (budget : ℝ)
    (call : Seat ℝ) (g : Cloth ℝ) : Prop :=
  ∀ x ∈ X, x ∈ rawShell 0.355 → |x 0| ≤ 1 →
    ∀ i j, |call g x i j| ≤ |budget|

namespace Impression

section
variable [Zoom]
omit [Request] [Design] [Forecast] [Block]

omit [Zoom] in
private theorem four {x : V 4} (hx : x ∈ rawShell 0.355) (ht : |x 0| ≤ 1) (i : Fin 4) :
    |x i| ≤ |4| := by
  have hs : Ax.srad x ^ 2 ≤ 4 ^ 2 := by
    change |Ax.srad x - 3| ≤ _ at hx
    rcases abs_le.mp hx with ⟨hl, hr⟩
    have : (0.355 : ℝ) = 355 / 1000 := by norm_num
    rw [this] at hl hr
    rarith [hl * hr, hr]
  rw [Ax.srad_sq] at hs
  have hi : (x i)^2 ≤ 4 ^ 2 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact (sq_le_sq.mpr (ht.trans (le_abs_self _))).trans (by norm_num)
    all_goals rarith [hs, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  exact sq_le_sq.mp hi

private theorem reads_shell (x : Hy (V 4))
    (hx : Ev (x ∈ rawShell 0.355)) (ht : Ev (|x 0| ≤ 1)) :
    ∃ y : Point, Reads y x := by
  refine ⟨fun i => K.of (x i), fun i => Moderate.reads ?_⟩
  exact (Moderate.const 4).of_bound (.of_abs_le ((hx.and ht).mono fun h => four h.1 h.2 i))

private theorem reads355 : Reads (0.355 : K) (fun [UIdx] => 0.355) := by
  have he : K.real 0.355 = 0.355 := by norm_num [map_div₀, map_ofNat]
  rw [← he]
  exact Reads.real _

private theorem shell_35 [AxK.Theory] (y : Point) (hy : y ∈ shell 0.35) :
    Ev (rep y ∈ rawShell 0.355) :=
  (((AxK.model_srad (Set.mem_univ y) (.rep y)).sub (.ofNat 3)).abs.ev_lt reads355
    (lt_of_le_of_lt hy (by norm_num))).mono le_of_lt

private theorem shell_36 [AxK.Theory] {x : Hy (V 4)} {y : Point}
    (h : Reads y x) (hx : Ev (x ∈ rawShell 0.355)) :
    y ∈ shell 0.36 :=
  le_trans (((AxK.model_srad (Set.mem_univ y) h).sub (.ofNat 3)).abs.le reads355 hx)
    (by norm_num)

end

section
variable [Zoom] [AxK.Theory]
omit [Block]
variable {X : Hy (Set (V 4))} {bud : Hy ℝ} {call : Hy (Seat ℝ)} {raw : Hy (Cloth ℝ)}
  {a : Agency} {U : Set Point} {w p q : ℝ} {P : Roger} {g : Cloth K}

/-- Write an archive at a reduced price. -/
theorem write
    (h : Stationed a U 0.36 w p P g)
    (link : a.Seal 0 call U)
    (model : ModelsOn g raw Set.univ)
    (halo : ∀ y (x : Hy (V 4)), Reads y x → Ev (x ∈ X) → y ∈ U)
    {b : K} (rb : Reads b bud) (hb : ExactPrice q b) (hq : q < p) :
    Ev (impression X bud call raw) := by
  have M := link h.standing model
  unfold impression
  refine ev_forall.mpr fun x => ev_imp.mpr fun hX =>
    ev_imp.mpr fun hx => ev_imp.mpr fun ht => ?_
  obtain ⟨y, hy⟩ := reads_shell x hx ht
  have hm := halo y x hy hX
  have earn := h.earns y hm (shell_36 hy hx) 0
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  have he := (M hm hy).entry i j
  exact (he.abs.ev_lt rb.abs (((earn i j).high hq).abs_lt hb.low)).mono le_of_lt

/-- A checkpoint certifies accuracy even after changing price frames. -/
theorem read [KeeperTheory]
    (h : Ev (impression X bud call raw))
    (stand : a.Standing (static g)) (warm : Warm w P g)
    (ok : a.OK) (spin : a.Spin still)
    (link : a.Seal 0 call U)
    (model : ModelsOn g raw Set.univ)
    (halo : ∀ y ∈ U, ∀ x : Hy (V 4), Reads y x → Ev (x ∈ X))
    (shift : ∀ x ∈ U, ∀ t, AxK.shiftT t x ∈ U)
    {b : K} (rb : Reads b bud) (hb : ExactPrice q b) (hp : p ≤ q) :
    Stationed a U 0.35 w p P g := by
  refine ⟨stand, warm, ?_⟩
  have M := link stand model
  have gram := spin stand (invariant_static warm.toKSymM)
  have clock := stationary_slice gram (ok.symm stand) 0
  intro x hx hr v
  let y := AxK.shiftT (-x 0) x
  have hy := shift x hx (-x 0)
  have ry : y ∈ shell 0.35 := by
    unfold y
    change |_ - 3| ≤ _
    rw [AxK.srad_shiftT]
    exact hr
  have ht : Ev (|rep y 0| < 1) :=
    ((Reads.rep y).apply 0).abs.ev_lt .one (by change |x 0 + -x 0| < 1; simp)
  change Price p (slice (a.eff (static g)) v x)
  rw [slice_eq_of_still gram v 0, ← (clock.toric x).time (-x 0)]
  intro i j
  apply (hb.price.mono hp).of_abs_le
  apply ((M hy (.rep y)).entry i j).abs.le rb.abs
  filter_upwards [h, halo y hy _ (.rep y), shell_35 y ry, ht] with l h hx hr ht
  exact h _ hx hr ht.le i j

end
end Impression

open Desk

/-- Budget for the archive impression at a given page. -/
def budget (m : Mark) : ℝ := m.F ^ (-(150 * (m.page.v 234.8 : ℝ)))

theorem reads_budget [Zoom] [Desk] [Desk.Compact] [Calendar] [Bell] [AlmanacTables] (i : ℤ) :
    Reads (mon (150 * (Calendar.slip i).year.farPay)) (budget (here.shift i)) := by
  have he : 150 * (Calendar.slip i).year.farPay = fy i (150 * (menu i).v 234.8) := by
    rw [fy, fw_eq, Desk.stride, Desk.Compact.compact]
    change 150 * ((xw i * (menu i).ratio) * (menu i).v 234.8) = _
    rarith
  rw [he]
  exact (reads_pow_F i _).congr ((page_shift i).mono fun he => by rw [budget, he])

/-! ## Brokerage from the waste reservoirs

Through the ladder we haven't yet spent the reservation in the pole solve.
Asking for its valve or divergence requires us to be at the last
rung, giving access to its waste clearance. Conversely on earlier
rungs the asking price is insufficient for later layers: it suffices
to retire them by price, not requiring route eligibility of their
tapers.
-/

section
omit [Block]
variable (y : Year)

theorem rung_cheap {j k : Year.Rank} (h : j < k) :
    stop y j + 100 * (Dial.dawn y).gain < y.cheap k / 2 := by
  have Pk : stop y k = 10^30 * y.cheap k := by
    change 10 * (y.p k * 10^15) = 10^30 * (y.p k / 10^14)
    rarith
  rarith [Pk, stop_gap y h, Dial.dawn_start_stop y j, (Dial.dawn_armed y).gain_start,
    (Dial.dawn y).gain_pos]

end

theorem cheap_after_rung (i : ℕ) {k : Year.Rank} (hk : k ≤ 9)
    (after : opening.stage i < k) :
    opening.ask i + 20 * opening.gain < openingYear.cheap k / 2 := by
  have h := (opening.stage_bound i).resolve_left (after.trans_le hk).ne
  change _ ≤ stop openingYear _ + _ at h
  have h₁ : _ + 100 * opening.gain < _ := rung_cheap openingYear after
  rarith [h₁, h, opening.gain_pos]

theorem reserve_rung {fee : ℝ} (fee_min : stop openingYear 8 + 100 * opening.gain ≤ fee)
    {i} (asks : fee ≤ opening.ask i + 2 * opening.gain) :
    opening.stage i = 9 := by
  by_contra ne
  have le := opening.stage_le i
  have lt : (opening.stage i).val < 9 := (lt_of_le_of_ne le ne : opening.stage i < 9)
  have h := (opening.stage_le_iff i (by decide : (8:Year.Rank) < 9)).mp
    (show (opening.stage i).val ≤ 8 by omega)
  change _ ≤ stop openingYear _ + _ at h
  rarith [h, fee_min, asks, opening.gain_pos]

open Banks

/-- The wager offered by the pole construction. It expects divergence
off an exit stripe. -/
structure Wager [Backdrop] [Vista] (P : Roger)
    (d : Dawn) (p : Pipe) (fee : ℝ) (J : Cloth K) : Prop where
  pricey : stop openingYear 8 + 100 * opening.gain ≤ fee
  warm : Regular opening.first P J
  symm : KSymM J
  support : Function.support J ⊆ p.rect 0.220 0.660
  bound : Price fee J
  div : ∀ x ∉ d.route 9,
    Price (fee + 16 * opening.gain) (EE.Spot.divDen dawnVenueK J x)

theorem reserve [Backdrop] [Vista] {p : Pipe} {fee : ℝ} {J : Cloth K}
    {d : Dawn} {P : ℕ → Roger}
    (w : Wager (P 0) d p fee J) (t : d.Ticket (d.arena P)) (r : p.Ticket)
    (exit : p.Exit (d.route 9)ᶜ)
    (track : ∀ i ≤ opening.N, p.Track (P i)) :
    Reserved opening (d.arena P) dawnVenueK ⟨fee, J, p.ribbon⟩ := by
  have key {i} (hi : i ≤ opening.N) (asks : fee ≤ opening.ask i + 2 * opening.gain) :
      (d.arena P).deep i ⊆ (d.route 9)ᶜ := by
    have h := t.outer _ hi
    rw [reserve_rung w.pricey asks] at h
    exact h
  refine
    { toRegular := ?_
      toKSymM := w.symm
      fee := (Dial.dawn_start_stop openingYear 8).trans ?_
      stable := r.stable
      ribbon := r.shell
      expands := r.expands
      bound := w.bound
      support := w.support.trans (r.inner 0 (Nat.zero_le _))
      div := ?_
      valve := ?_ }
  · rw [Dial.width_zero]
    exact w.warm
  · change _ ≤ fee
    rarith [w.pricey, opening.gain_pos]
  · intro i hi asks x hx
    exact w.div x (key hi.le asks hx)
  · intro i hi asks
    change fee + _ < _ at asks
    have h := key hi.le (by rarith [asks, opening.gain_pos])
    exact r.valve _ hi (fun _ hx => exit ⟨h hx.1, hx.2⟩) (track _ hi)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage
