module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Lit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderIris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Server

/-!
# Opening the arena

Choices of apertures; instantiating the hall conditions. This
discharges the contracts in `Book`. In particular, we spell out
the exact compatibility between the year ticket used at dawn and
the ticket used in the first main step, despite possible differences
in the raw annulus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section
noncomputable section

section
namespace Aperture

variable [Request] [Design] [Forecast] [Block]
  [Relay.EtaStop] [RSky.MoonTheory]

theorem below_ceiling :
    ∃ a : Aperture,
      @Valid _ _ _ _ a ∧
      @Perennial _ _ _ _ a ∧
      @Silo.Rain.ApertureSpec _ _ _ _ a ∧
      @Relay.EtaStop.Ok _ _ _ _ _ a := by
  let η := min Relay.EtaStop.ceiling 1e-10
  have pos : 0 < η := lt_min Relay.EtaStop.pos (by norm_num)
  have tiny : η < 1e-9 :=
    lt_of_le_of_lt (min_le_right _ 1e-10) (by norm_num)
  obtain ⟨a,ha,f,g,s⟩ := exists_aperture pos tiny
  exact ⟨a,f,g,s,⟨ha.le.trans (min_le_left ..)⟩⟩

@[instance_reducible, expose]
def chosen : Aperture :=
  below_ceiling.choose

section
attribute [local instance] chosen

theorem chosen_valid : Valid :=
  below_ceiling.choose_spec.1

theorem chosen_perennial : Perennial :=
  below_ceiling.choose_spec.2.1

theorem chosen_narrow : Silo.Rain.ApertureSpec :=
  below_ceiling.choose_spec.2.2.1

theorem chosen_ok : Relay.EtaStop.Ok :=
  below_ceiling.choose_spec.2.2.2
end
end Aperture
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Aperture.chosen
  SmoothBranching.ADS.Ext.Aperture.chosen_valid
  SmoothBranching.ADS.Ext.Aperture.chosen_perennial
  SmoothBranching.ADS.Ext.Aperture.chosen_narrow
  SmoothBranching.ADS.Ext.Aperture.chosen_ok

/-! ## Erosion budget

The level estimate uses just the Lipschitz constant (glider width).
For the satellite exclusion wall we use its arc bound.
-/

section
namespace Silo
open Ultra ZoomCalc T.Glide
open Calendar Stage

section
variable [Zoom]

private theorem level_price {a : Hall K} {w p : ℝ}
    (h : a.ann.Regular w)
    {z z' : Fin 4 → K} (e : Price p (z' - z)) :
    Price (p - w) (a.level z' - a.level z) := by
  let r := ∑ i, |(z' - z) i|
  have er : Price p r := Price.sum (fun i _ => (e.apply i).abs)
  have fee : Price (p - w) (100 * r / a.ann.len) := by
    have := ((Price.ofNat 100).mul er).mul h.len.inv
    rwa [zero_add, ← sub_eq_add_neg, ← div_eq_mul_inv] at this
  have diff : Price (p - w) (a.ann.pitch z' - a.ann.pitch z) :=
    fee.of_abs_le ((h.pitch_lip z' z r
      (fun i => Finset.single_le_sum (f := fun j => |(z' - z) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans (le_abs_self _))
  unfold Hall.level Ann.level Ann.x
  rw [← mul_sub, sub_sub_sub_cancel_right]
  have := (Price.one.of_le h.a.pos.le h.a_le).mul diff
  rwa [zero_add] at this

private theorem hall_sound [ArcTheory] {a : Hall K} {w fee : ℝ}
    (hs : 0 < a.s) (hl : Low w a.s)
    (he : Stamp 0 a.eta) (tiny : a.eta ≤ 1e-9)
    (h : a.ann.Regular w)
    {raw : Hy ((Fin 4 → ℝ) → ℝ)}
    (ex : T.Bridge.Exclusion fee a.off raw)
    (le : fee ≤ w)
    (disk : a.lane ≠ .main → ∀ z, 0 < a.level z → 2 < Hall.radius z ∧ Hall.radius z < 4) :
    a.Sound w where
  nonneg := h.width
  s_pos := hs
  s_low := hl
  eta_pos := he.pos
  eta_exact := he.exactPrice
  eta_tiny := tiny
  lifts_level := LiftsOn.mul (.const _) (h.pitch_lifts.sub (.const _))
  lifts_off := ex.width.lifts
  disk := disk
  level_time t z := congrArg a.ann.x (h.pitch_time t z)
  level_rot t z := congrArg a.ann.x (h.pitch_rot t z)
  off_time := ex.time
  off_rot := ex.rot
  level_lip _ := level_price h
  off_lip hp z z' e := by
    have := (ex.width.hol z).price_sub_disc (fun y _ => ex.price.apply y)
      (e.high (le.trans_lt hp)) mem_disc_self e
    rw [zero_add] at this
    exact this.mono (sub_le_sub_left le _)

end

/-! ## The arena at a calendar -/

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
private theorem years_cover (l : Lane) :
    (s 400 : ℝ) - s 300 / 2 ≤ l.startWt ∧
    (s 476 : ℝ) ≤ l.startWt := by
  cases l <;> simp only [Lane.startWt] <;> eprice []

omit [Forecast] in
private theorem years_dawn :
    (s 582 : ℝ) ≤ Lane.main.startWt := by
  simp only [Lane.startWt]
  eprice []

variable [Aperture] [Vista]

section
variable [ArcTheory] [Forecast.Ready] [Bell] [AlmanacTables] [Zoom] [Desk] [Calendar]
  [Aperture.Perennial] [Desk.Compact]
  (r : Hy (Ann ℝ))
local notation "A" => arenaK lane world r

private theorem calendar_hall
    (regular : ∀ {i}, Run i → (A).ann.Regular (slip i).x)
    (ex : T.Bridge.Exclusion (dw * s 476) (A).off (visit Vista.off))
    (link : (A).ann.Link r)
    (enough : Ev ((arena lane world r).d ≤ (arena lane world r).eta))
    (disk : (A).lane ≠ .main →
      ∀ z, 0 < (A).level z → 2 < Hall.radius z ∧ Hall.radius z < 4) :
    Conditions A ∧ (A).Link (arena lane world r) := by
  have c := arenaK_coins lane r
  obtain ⟨eta,e,tiny⟩ := arenaK_eta lane r
  have l := arenaK_link lane r link ex.models eta
  refine ⟨⟨c,?_,l.d.le l.eta enough,?_,?_⟩,l⟩
  · intro i hi
    have y := years_cover lane
    have room {f} (h : f ≤ lane.startWt) : dw * f ≤ (slip i).x :=
      (mul_le_mul_of_nonneg_left h dw_nonneg).trans (x_ge hi)
    exact ⟨hall_sound c.s.pos (c.s.low.mono (room y.1)) e tiny (regular hi) ex (room y.2) disk,
      Desk.xw_pos _, mon_pos _, .mon _⟩
  · refine l.s.le .one (.of_forall ?_)
    intro u
    let := world
    exact photonWidth_lt_one.le
  · refine l.h.le l.s (.of_forall ?_)
    intro u
    let := world
    exact h_lt_photonWidth.le

end

/-! ## At dawn -/

variable [Bell] [Early]

theorem airTheory [ArcTheory] [Forecast.Ready] [Aperture.Valid] [Aperture.Perennial]
    [Early.Safe] [T.Bridge.Outlook] : AirTheory := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  have d1 : dw = 1 := dw_early (Calendar.early_of_le (i := 0) 0 (ev_const.mpr le_rfl))
  obtain ⟨conditions,link⟩ := calendar_hall Early.ann
    (fun {i} hi => Early.Safe.regular.mono (years_dawn.trans
      (by simpa only [d1, one_mul] using! x_ge hi)))
    (by rw [d1, one_mul]; exact T.Bridge.Outlook.exclusion)
    Early.Safe.link (enough_aperture .main)
    (fun h => (h rfl).elim)
  exact ⟨conditions,
    ⟨⟨rfl, rfl, .of_forall rfl, .of_forall rfl, .of_forall rfl, .of_forall rfl⟩,
      link, Dawn.link .main, (T.Bridge.Outlook.view .main).firm.models⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.airTheory

end Silo
end

/-! ## At a step -/

section
namespace Silo
open Ultra ZoomCalc Stage
open Stage.Scenario Desk
open Calendar (slip today)
open T.Glide

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block] [Script]

omit [Script] in
private theorem dawn_links [Vista] [Aperture] [Early] [Bell] [AirTheory] :
    dawnHallK.Link dawnHall ∧ ModelsOn dawnVenueK dawnVenue Set.univ :=
  letI := Dawn.desk .main
  letI := Dawn.calendar .main
  letI := AlmanacTables.dummy
  ⟨AirTheory.ticket.link, AirTheory.ticket.models⟩

section Compatibility
variable [Desk] [Compact] [Scenario]

private theorem actual_world (he : ¬ Late) :
    (fun [UIdx] => world) = fun [u : UIdx] => u :=
  funext fun _ => Scenario.actual he

variable [Vista]

private theorem venue_real (he : ¬ Late) (hm : Scenario.lane = .main) [u : UIdx] :
    point.venue = dawnVenue := by
  change @Vista.venue _ _ _ _ _ Scenario.lane world = _
  rw [Scenario.actual he, hm]
  rfl

private theorem venue_dawn (he : ¬ Late) (hm : Scenario.lane = .main) :
    venue = dawnVenueK :=
  congrArg (shadowZ _ _) (funext fun _ => venue_real he hm)

variable [Aperture] [Early]

private theorem dawn_arena (he : ¬ Late) (hm : Scenario.lane = .main) :
    arenaK Scenario.lane world Early.ann = dawnHallK := by
  rw [actual_world he, hm]
  rfl

variable [Anticipation]

private theorem hall_dawn (he : ¬ Late) (hm : Scenario.lane = .main) :
    hall = dawnHallK := by
  have a : Ann.shadow point.env.ann = Ann.shadow Early.ann :=
    Anticipation.holds.ann_main he hm
  unfold hall
  rw [← dawn_arena he hm]
  unfold arenaK
  rw [a]
  rfl

variable [Bell] [AlmanacTables]

private theorem compatible (h : (slip 0).age = 0) (hm : Scenario.lane = .main) :
    nowTicket = dawnTicket := by
  have he := today.early (h ▸ by decide)
  have hs := Calendar.dawn today h
  rw [show Calendar.lane = _ from hm] at hs
  unfold nowTicket dawnTicket
  congr 1
  · exact funext fun _ => ite_eq_left ⟨h,hm⟩
  · exact hall_dawn he hm

private theorem dawn_edition [AirTheory] (h : (slip 0).age = 0) (hm : Scenario.lane = .main) :
    Edition 0 nowTicket venue := by
  have he := today.early (h ▸ by decide)
  rw [compatible h hm, venue_dawn he hm]
  have hs := Calendar.dawn today h
  have hr := Calendar.dawn_raw today h
  rw [show Calendar.lane = _ from hm] at hs hr
  refine ⟨⟨(dawn_arena he hm).symm, hs.symm, .of_forall ?_, .of_forall ?_, .of_forall ?_,
    hr.mono Eq.symm⟩, dawn_links.1, Dawn.link .main, dawn_links.2⟩
  · intro
    exact (Scenario.actual he).symm
  · intro
    rw [Calendar.actual he, show Calendar.lane = _ from hm]
    rfl
  · intro
    exact (venue_real he hm).symm

end Compatibility

omit [Block] [Script] in
private theorem tiny_fee (x : ℝ) (hx : 0 < x) (m : Menu) :
    fee x m ≤ x :=
  div_le_self hx.le (one_le_pow₀ (Nat.one_le_cast.mpr (m.pos (by decide))))

variable [Vista] [Aperture] [Bell] [AlmanacTables]

private theorem step_hall [ArcTheory] [Forecast.Ready] [Aperture.Perennial]
    [enoughAperture.Read] [Safe] [T.Bridge.Outlook] [T.Bridge.Survey] [T.Fill.Entry]
    [Zoom] [Desk] [Compact] [Scenario] :
    Conditions hall ∧ hall.Link point.hall :=
  calendar_hall point.env.ann
    (fun {i} hi => (Safe.holds.regular i hi).mono (tiny_fee _ (xw_pos _) _))
    T.Bridge.Survey.exclusion Safe.holds.link
    (Scenario.point_good.mono (fun h => enoughAperture.Read.get _ h))
    T.Fill.Entry.holds.disk

section

variable [z : Zoom] [Desk] [Compact] [Scenario]

private theorem standard_edition
    (l : hall.Link point.hall) (m : ModelsOn venue point.venue Set.univ)
    (i : ℤ) :
    Edition i ⟨(fun [_] => imprint (point.shift i)), hall, slip i⟩ venue :=
  ⟨⟨rfl, rfl, .of_forall rfl, .of_forall rfl, .of_forall rfl, .of_forall rfl⟩, l, link i, m⟩

private theorem current_edition [Early] [AirTheory] [Anticipation]
    (l : hall.Link point.hall) (m : ModelsOn venue point.venue Set.univ) :
    Edition 0 nowTicket venue := by
  by_cases a : (slip 0).age = 0 ∧ Scenario.lane = .main
  · have := Scenario.zoom (today.early (a.1 ▸ by decide))
    subst z
    exact dawn_edition a.1 a.2
  rw [show nowTicket = ⟨(fun [_] => imprint (point.shift 0)), hall, slip 0⟩ from ?_]
  · exact standard_edition l m 0
  unfold nowTicket
  congr 1
  funext
  rw [Input.shift, Mark.shift_zero]
  exact ite_eq_right a

end

theorem frontTheory [Early] [AirTheory]
    [ArcTheory] [Forecast.Ready] [Aperture.Perennial] [enoughAperture.Read]
    [Safe] [Anticipation] [T.Bridge.Outlook] [T.Bridge.Survey] [T.Fill.Entry] :
    FrontTheory where
  conditions := step_hall.1
  link := step_hall.2
  venue_link := fun [_] [_] [_] [_] => T.Bridge.Survey.view.firm.models
  now := current_edition step_hall.2 T.Bridge.Survey.view.firm.models
  next := standard_edition step_hall.2 T.Bridge.Survey.view.firm.models 1
  hall_dawn := hall_dawn
  venue_dawn := venue_dawn
  ticket_dawn := compatible

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.frontTheory

end Silo
end

/-! ## Ledger at the current year -/

namespace Silo
open Ultra ZoomCalc Stage Stage.Scenario
open Calendar (slip today)
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Script] [RSky.Lamp]

theorem grazing_link [RSky.Lit] [Zoom] [Desk] [Desk.Compact] [Scenario]
    (y : Slip) (r : Hy (Almanac ℝ)) :
    Relay.Grazing.Link (if lane = .main then RSky.Lamp.k world y 0 else .blank)
      (if lane = .main then RSky.Lamp.raw world r 0 else .blank) := by
  by_cases h : lane = .main
  · simp only [ite_eq_left h]
    exact (RSky.Lit.main h y).link r .zero
  · simp only [ite_eq_right h]
    exact .blank

variable [Aperture] [Vista] [T.Glide.Early]
  [Cast] [NomNow] [Warden.Archive] [Warden.Now]

theorem nowTheory [FrontTheory] [RSky.Lit] : NowTheory where
  current_dawn h hm := by
    dsimp only [current, dawn]
    congr 1
    · exact FrontTheory.ticket_dawn h hm
    · funext v
      have he := today.early (h ▸ by decide)
      rw [ite_eq_left h, Warden.Now.zero h v, FrontTheory.hall_dawn he hm, FrontTheory.venue_dawn he hm]
      rfl
  ledger h v := by
    simp only [current]
    rw [ite_eq_right h, Warden.Now.const v]
    exact ⟨(Warden.Now.mount h).models, grazing_link (slip 0) point.almanac⟩
  ledger_const _ u v := by
    simp only [current]
    rw [Warden.Now.const u, Warden.Now.const v]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.nowTheory

end Silo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
