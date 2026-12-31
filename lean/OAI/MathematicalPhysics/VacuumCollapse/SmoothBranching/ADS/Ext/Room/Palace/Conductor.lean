module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Ovation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankPersey
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Edge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Conducting renewal on far exposures

This file closes the splice arguments for ADS `rattach`,
also covering the startup overlap and optics payments.
It's assembly glue *inside* the step of the compact iteration:
we can afford the geography, sweep schedules and agreement
inputs needed to make all the offers and apply the comparison
theorems with the actual data of the years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open Ultra ZoomCalc Stage Stage.Scenario Relay Silo

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Aperture] [Vista] [T.Glide.Early] [RSky.Lamp]
variable [Script] [Cast]

attribute [local instance] Scenario.calendar

/-! ## Geography -/

omit [T.Glide.Early] [RSky.Lamp] [Cast] in
theorem makeCliff [T.Fill.Edge] : Cliff where
  depth x m := T.Fill.Edge.depth m x

variable [D.Geo.Widget] [Press] [Loom] [T.Disk.Engine]

local notation "y" => Calendar.slip 0
open Silo.Passport

omit [Aperture] [Vista] [T.Glide.Early] [RSky.Lamp] [Script] [Cast] in
theorem worldwide [D.Geo.Ward] [D.Geo.Scallops] [Forecast.Ready]
    [Zoom] [Desk] [Desk.Compact] [Calendar] {b : Brochure} {i}
    (m : Calendar.lane = .main) (r : Calendar.Run i) (main : b.hall.lane = .main)
    (date : b.slip = Calendar.slip i) (d : b.hall.d = Calendar.scale)
    (v : D.Scope.View b) (f : b.toTicket.vintage.Fresh) : Globe b :=
  have s := f.swash
  globe_of_physical m r main date d v s.foam (fun _ _ h _ => s.tide h (D.Geo.Vintage.eligible ..))

variable [Grain] [Peaks] [Facia] [Rider]
variable [NomNow]

structure Usable [Zoom] [Desk] [Desk.Compact] [Scenario] (s : Stagebill) : Prop where
  province : Province.actual.OK
  bill : s.OK Province.actual
  plays : Plays s.b
  globe : Globe s.b
  wide (v) : UniformZ (y).year.B0 (s.b.nom v)

class BankA : Prop where
  today [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Usable todayBill

class BankB [NomNext] : Prop where
  later [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Usable laterBill
  together [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → Licensed Province.actual current ahead ∧ PlaysOn current ahead

section
variable [D.Geo.Ward] [D.Geo.Scallops] [Forecast.Ready] [Keel] [Meridian] [Lock] [Cordial]

theorem makeBankA [Draw] [D.Scope.Now] : BankA where
  today m :=
    have a := Draw.today
    have p := Cordial.ok m
    { province := p
      bill := a.relay m
      plays := plays p (a.relay m)
      globe := worldwide m Calendar.today m rfl rfl D.Scope.Now.view a.fresh
      wide v := (Sweep.slice_uniform a.taut.width v).mono' (by
        change wage ≤ _
        unfold wage Warden.stipend
        split <;> eprice [(y).pos]) }

theorem makeBankB [NomNext] [NextDraw] [D.Scope.Ahead] : BankB where
  later m :=
    have a := NextDraw.later
    have p := Cordial.ok m
    { province := p
      bill := a.relay m
      plays := plays p (a.relay m)
      globe := worldwide m (Calendar.run (by decide)) m rfl rfl D.Scope.Ahead.view a.fresh
      wide v := (Sweep.slice_uniform a.taut.width v).mono' (by
        change Passport.advance ≤ _
        unfold Passport.advance
        eprice [(y).pos]) }
  together m := ⟨licensed (NextDraw.joint m) rfl, playsOn (Cordial.ok m) (NextDraw.joint m) rfl⟩

end

/-! ## Startup: the polarized call -/

variable [Inset] [Keel]

structure Early [Desk] [Desk.Compact] [Scenario] [Hand] : Prop extends Morning.Wake where
  fees : Usable todayBill
  birth : Wallet.Birth Province.actual dawn
  house : House dawn (Keel.pier dawn)

class Matin : Prop where
  early [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (y).age = 0 → Early

theorem makeMatin [BankA] [Meridian] [Gulf.Channel] [MorningBank] [Cliff]
    [Warden.Archive] [NowTheory] [FrontTheory] : Matin where
  early m a := by
    have w := Morning.wake m a
    have b := BankA.today m
    have h : Wallet.Birth Province.actual dawn := by
      unfold Province.actual
      rw [w.hall,w.venue]
      exact ⟨by rw [← w.current]; exact a,fun _ => rfl,fun _ => rfl,MorningBank.agrees⟩
    refine ⟨w,b,h,?_⟩
    rw [← w.current] at h ⊢
    exact {
      toGlobe := b.globe
      steady := by rw [w.current]; intro v; rfl
      plan := Gulf.Channel.plan b.province b.bill
      safe := Meridian.pier b.province b.bill h
      depth := fun x => Cliff.depth x m
      s_pos := s_pos }

open Station

variable [Backdrop] [DawnStock] [Ell.KRespond]
variable [Pen.Press] [Pen.Chief]

namespace Morning

theorem makeStudio [Matin] [MorningBank] [Pairs.Registry] [Room.Reservation]
    [Polar] [Ell.Respond] [BackdropFit] [DawnProgram] [DawnShow] : Studio where
  works m a := by
    have h := Matin.early m a
    obtain ⟨i,g,c⟩ := Polar.crest
    have pos := (Sweep.fees Y.year).pay_pos.le
    refine ⟨g,i, {
      house := h.house
      d := h.hall ▸ Calendar.stamp_scale.pos
      s := h.hall ▸ h.fees.province.conditions.s_le_one
      venue := BackdropFit.isOpen.wholesome
      fake := DawnShow.reel.agrees
      grant := fun r =>
        letI := Dawn.desk .main
        letI := Dawn.calendar .main
        letI := AlmanacTables.dummy
        (MorningBank.purse r).license
      ink := Room.Reservation.warranty c.can
      stand := c.standing
      wide := c.regular.toUniformZ
      time := c.time
      close := c.close
      gap := c.gap
      support := c.support
      equation := fun v x hx => (c.equation v x hx).mono ?_
    }, ⟨c.broad,fun x hx ox => (c.arms x hx ox).mono ?_⟩⟩
    all_goals
      rw [Polaris.payday, ← year]
      exact mul_le_mul_of_nonneg_right (by norm_num) pos

end Morning

/-! ## Admission to comparisons -/

variable [Harbor.Morn] [Harbor.Shed]

section
omit [Pen.Press] [Pen.Chief]
variable [NomNext] [BankA] [TripBank]

theorem makeAdmission [BankB] : Admission where
  home m := ⟨(BankA.today m).province,(BankA.today m).globe,(BankB.later m).globe⟩
  actual m := (BankB.together m).1
  auxiliary m i :=
    licensed (TripBank.purse m (.inl (primary_regular i))).cash.ensemble rfl
  now m := (BankA.today m).wide
  after m := (BankB.later m).wide

theorem makeAscent [NewStock] : Ascent where
  summit m := by
    have p := TripBank.purse m (.inl (reserve_regular true))
    have f := p.funds.use (w := fullRun.wind) (.venue (j := .face .wide 4) (z := 0)
      (by change 4 ∈ Zones.levels; norm_num [Zones.levels]) nofun)
    exact {
      main := m
      province := (BankA.today m).province
      annual := ⟨_,(BankA.today m).bill,rfl⟩
      cash := p.cash
      upper := p.lease.2.1 rfl
      windy := f.2.1
      unpatch := f.2.2 }

end

/-! ## A schedule on the year's credit -/

section
omit [Cast] [NomNow] [RSky.Lamp] [T.Glide.Early]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Standing credit at a stage (usable with whichever sweep). -/
structure Audience (n : ℤ) (p : Packet) (tank : Cloth K) : Prop where
  purse {k : Case} : k.Regular → p.Purse k n Province.actual (Era.strike p.y.age)
  good : (run p tank).score.Good
  play : Sweep.Playbook p (run p tank).score

namespace Audience

variable {n : ℤ} {p : Packet} {tank : Cloth K} (a : Audience n p tank)
include a
omit [DawnStock] [Ell.KRespond] [Harbor.Morn] [Harbor.Shed]

theorem live : (run p tank).Live where
  good := a.good
  play := a.play
  license r := (a.purse r).license
  solvent r := (a.purse r).cash.solvent

theorem high [Range] :
    (p.ensemble (primary true) n).coupon.HighReady Calendar.slow :=
  have b := a.purse (primary_regular true)
  Range.high b.province b.cash.ensemble (b.lease.2.1 rfl)

theorem low [Range] :
    (p.ensemble (primary false) n).coupon.LowReady Calendar.slow :=
  have b := a.purse (primary_regular false)
  Range.low b.province b.cash.ensemble (b.lease.2.2 rfl)

theorem temperate [Range] : (run p tank).Temperate :=
  ⟨fun _ => a.low.above, fun _ => a.high.below⟩

theorem book [Lock] (i) : Wallet.FrameSafe ((run p tank).today i) :=
  have b := a.purse (primary_regular i)
  Lock.frame b.province b.cash.ensemble.y

theorem sound [Forecast.Ready] [Range]
    (m : lane = .main) (place : p.hall = hall) (date : p.y = y)
    (toric : ∀ x, AxK.ToricAt tank x)
    (fake : ∀ x, 0.38 ≤ |Hall.radius x - 3| → tank x = venue x)
    (light : ∀ v x, 0.38 ≤ |Hall.radius x - 3| → p.sun v x = venue x) :
    (run p tank).Sound venue where
  toLive := a.live
  toTemperate := a.temperate
  mz := show p.hall.mz = _ from place.symm ▸ mz m
  scale := show 0 < p.hall.s from place.symm ▸ s_pos
  small := show p.hall.s ≤ 1 from place.symm ▸ s_le
  low := by
    change Low (entryWidth p.y.year) p.hall.s
    rw [place,date]; exact (s_low m).mono (by eprice [(y).pos])
  X := by
    change p.y.X = mon (-p.y.x)
    rw [date]; rfl
  strike := by
    change ∀ {u t}, Ext.Round p.y.time.inherited p.y.time.slow u t → Era.strike p.y.age u t
    rw [date]
    exact fun h => h.strike Calendar.today m
  toric := toric
  tank := fake
  sun := light

end Audience
end

/-! ## Single, double, encore -/

section
variable [Sweep.Broadside] [Sweep.Round] [StampBank]

theorem audience [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (m : lane = .main) :
    Audience 0 singlePacket twinMist :=
  ⟨StampBank.purse m,Sweep.Round.good m,Sweep.Round.play m⟩

theorem makePreparation [Brief] [Curtain] [BankA] [Shade] [Postage]
    [DawnProgram] [Ell.Respond] [BoxOffice] [Forecast.Ready] [Range] [Lock] : Preparation where
  front m := ⟨m,(BankA.today m).plays,Postage.now m⟩
  sound m :=
    have t := BoxOffice.ticket m
    (audience m).sound m rfl rfl t.twin.toric t.twinReel.agrees sun_out
  stamp m h :=
    ⟨(audience m).book,Curtain.picture m h,Sweep.Round.prints m h,link_here,rfl⟩

end

theorem makeReturns [NomNext] [NewStock] [Brief] [Sweep.Broadside] [Shade] [Preparation]
    [BankA] [BankB] [Circle] [Sweep.Trip] [TripBank] [Programmer] [Ell.Respond] [Screening]
    [Forecast.Ready] [Range] : Returns where
  back m := ⟨Preparation.front m,(BankB.together m).2,Circle.next m,(BankA.today m).globe.toBeyond⟩
  sound m :=
    have a : Audience 0 doublePacket newMist :=
      ⟨fun r => TripBank.purse m (.inl r),Sweep.Trip.good m,Sweep.Trip.play m⟩
    a.sound m rfl rfl (Screening.session m).toric (Screening.reel m).agrees sun_out
  meets m v := ⟨rfl,rfl,Sweep.Trip.meets m v,Sweep.Trip.pass m v⟩

section
variable [NomNext] [NewStock] [Sweep.Follow] [TomorrowBank]

theorem again [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (m : lane = .main) :
    Audience 1 tomorrowPacket newMist :=
  ⟨TomorrowBank.purse m,Sweep.Follow.good m,Sweep.Follow.play m⟩

theorem makeFinale [Written] [Brief] [Sweep.Broadside] [Sweep.Export]
    [Lock] [Supper] : Finale where
  live m := (again m).live
  meets m := ⟨rfl,rfl,Sweep.Follow.meets m,Sweep.Follow.pass m⟩
  stamp m :=
    ⟨(again m).book,Supper.picture m,Sweep.Export.prints m,Scenario.link 1,rfl⟩

end

/-! ## Startup: boundary and gauge matching

Completing the overlap argument with comparison at the polar
solution itself as competitor in the sweep.
-/

namespace Morning
open Harbor

theorem makeNightfall [Silver] [Range] [Matin]
    [DawnProgram] [Ell.Respond] [BoxOffice]
    [Shade] [Brief] [Sweep.Broadside] [Preparation] [Sweep.Round] [StampBank] :
    Nightfall where
  opens m age _ _ matins := by
    have h := Matin.early m age
    have a := audience m
    have showtime := BoxOffice.premiere m age
    have office (k) : nowOffice.brochure k = dawn := by
      rw [nowOffice_first age,Office.brochure_one,h.current]
    have dw : Calendar.dw = 1 := Calendar.dw_early h.early
    have std : Harbor.scenario = standard := by
      rw [Harbor.scenario,ite_eq_right h.early,standard]
      congr 1
      funext
      exact Scenario.actual h.early
    have paid (i) : coin = (singlePacket.ensemble (primary i) 0).coupon := by
      rw [coin,← office (primary i),← dw]; rfl
    refine ⟨Preparation.front m, {
      plays := by rw [← h.current]; exact h.fees.plays
      today := fun j => office (primary j)
      face := by
        rw [← h.current]
        exact fun _ _ => self_reflect h.fees.province h.fees.bill _ _ (by norm_num)
      live := a.live
      solo := rfl
      globe := h.house.toGlobe
      paid := (matins.grant (k := .dawn) rfl).ready
      venue := matins.venue
      wide := by rw [paid true]; rfl
      exposure := by intro i; rw [paid i]; cases i <;> rfl
      high := by rw [paid true]; exact a.high
      low := by rw [paid false]; exact a.low

      holds := ?_
      spin := congrArg Ground.a showtime.ground_eq
      sun := by
        intro v
        use Scenario.advance v
        change sun v = _
        unfold Scenario.sun
        rw [h.venue,std]
      tank := fun _ => by rw [fare,← h.year]; exact showtime.close }⟩
    intro i
    rw [paid i]
    have b := a.purse (primary_regular i)
    have g := Range.holds b.province b.cash.ensemble (by rw [← paid]; exact h.birth) rfl
    cases i
    · exact g.2 (b.lease.2.2 rfl)
    · exact g.1 (b.lease.2.1 rfl)

end Morning
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Palace.makeCliff
  SmoothBranching.ADS.Ext.Room.Palace.makeBankA
  SmoothBranching.ADS.Ext.Room.Palace.makeBankB
  SmoothBranching.ADS.Ext.Room.Palace.makeMatin
  SmoothBranching.ADS.Ext.Room.Palace.Morning.makeStudio
  SmoothBranching.ADS.Ext.Room.Palace.makeAdmission
  SmoothBranching.ADS.Ext.Room.Palace.makeAscent
  SmoothBranching.ADS.Ext.Room.Palace.makePreparation
  SmoothBranching.ADS.Ext.Room.Palace.makeReturns
  SmoothBranching.ADS.Ext.Room.Palace.makeFinale
  SmoothBranching.ADS.Ext.Room.Palace.Morning.makeNightfall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace
