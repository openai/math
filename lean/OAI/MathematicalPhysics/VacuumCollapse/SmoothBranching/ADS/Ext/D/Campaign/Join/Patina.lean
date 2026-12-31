module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Pressed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ArkRise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Blade

/-!
# The joins of the axial reduction

ADS dann. Use concrete chamber weather, join to the warm solution,
use both chamber solves, finish optics and walk away with the
earnings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false

noncomputable section

open ZoomCalc Stage Silo E E.Engine

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Cast] [Radios] [Size] [Network]
  [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [RSky.Lamp]
  [NomNext] [Permit]

/-! ## The weather -/

section

omit [Cast] [Radios] [Size] [Network] [Geo.Widget] [Relay.Press] [T.Disk.Engine]
  [Pen.Press] [Pen.Chief] [RSky.Lamp] [NomNext] [Permit] in
private theorem dance [Zoom] [Desk] [Desk.Compact] [Scenario] {a b i} :
    Campaign.Dance plans a b i ↔ Engine.Dance annual a b i := by
  constructor
  · rintro ⟨d, rfl, ⟨k, l⟩ | ⟨k, l⟩⟩
    · exact .beat (by rw [add_sub_cancel_right]; exact k) l
    · exact .rest (by rw [add_sub_cancel_right]; exact k) (by simpa using l)
  intro h
  refine ⟨a - b, (sub_add_cancel a b).symm, ?_⟩
  cases h with
  | beat k l => exact .inl ⟨k, l⟩
  | rest k l => exact .inr ⟨k, l⟩

variable [Geo.Camera] [Place.Socket] [G.Office] [G.Head.Flute] [G.Bank]
  [Charter] [Docket] [Chest] [Ward] [World] [TourTheory]
  [Axis.Theory] [VentTheory] [BoilerTheory]

/-- Invoke the idle program. We need axial stability on the warm
test; on the active test, a different checklist including angular
analyticity at slanted momenta. -/
private theorem invoke [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {id f}
    (hi : embassy.Identity id) (hf : Fits f) {τ : Season} (ht : τ.Valid)
    (test : G.Wx.Test ann (τ.scopes manifest) f) :
    let v := response id f
    (τ = .warm → Mist v.eff v.J) ∧
      (τ = .active 1 → Windage sessionFloor (funding id) f v.eff v.J) := by
  intro v
  have d := Docket.honest
  have c := d.insured
  -- Entry and payment.
  have e : embassy.Enters τ f :=
    ⟨eligible hf, joint hf, by rw [c.climate]; exact test⟩
  have seed := c.asset_base ht hi
  have pay := c.paid ht e seed
  have lit := c.idle_lit ht .full .full
  have tick := lit.ticket pay
  -- Widths and tests.
  obtain ⟨w, t⟩ := (c.soft_idle _ ht (g := v.eff)).mp tick.graded.eff
  rw [c.climate] at t
  have viewJ := c.outlook c.idle_valid ht (j := v.J) tick.graded.J
  constructor
  · rintro rfl
    exact ⟨t, fun _ x _ _ _ _ _ p => viewJ.axial rfl rfl _ p x _ _ _ _⟩
  intro act
  -- Symmetries and reality.
  have hot := World.hot d
  have self : embassy.Exchange .full f (embassy.base id) v f (embassy.base id) v :=
    d.tour.solve_self hot.sound (hot.place c.idle_valid ht (fun _ eq => by cases eq)) pay
  have real := self.real hf.real (fun a z => seed.real a z.1 z.2)
  have moves := self.moves (fun _ _ _ k => fit_turn hf (dance.mpr k)) seed.moving
  have shift {a b i} (k : Campaign.Dance plans a b i) : v.eff a = i.pull (v.eff b) :=
    ((pull_iff_match ..).mpr (moves.eff (dance.mp k))).symm
  -- Receipts.
  have bare (a) : Raw.PriceOn port Erase.cushion (v.J a - Score.Q (f a)) :=
    (Ward.dispensed.pass ht pay seed.price a).2.2.J a
  have le : Radios.main.w ≤ tight := by rw [Permit.legacy.width]; fare
  refine {
    paid := Ward.dispensed.fare ht hi e hf.real
    width := by rw [Permit.legacy.width]; exact w
    symm a X := ?_
    real := real.eff
    beat k a := (shift (b := a) ⟨_, rfl, .inl ⟨k, rfl⟩⟩).trans (Rotate.Iso.pull_ident _)
    shift k a := shift ⟨_, rfl, .inr ⟨k, rfl⟩⟩
    sound := {
      lifts := viewJ.lifts
      hol a z hz := (viewJ.hol a z hz).mono (disc_anti le)
      moves k := moves.J (dance.mp k)
      scaled k l := (self.scale k l).J
      bare := bare 0
    }
    bare := bare
    whole := real.J
    arc := ?_
  }
  · refine Band.Assay.mean_symm ?_ X
    unfold v response Office.run Rig.solve
    rw [Furnace.solve_F]
    exact fun z => lit.valid.symm (tick.ready a z.1) z.2
  · -- Slanted momenta on a test stay in the scope where the optical
    -- response passes the probe.
    rintro a u ⟨onTrack, s, m, h⟩ p hp slit
    refine viewJ.probe ?_ h hp ?_
    · change s ∈ embassy.climate τ
      rw [c.climate, act]; exact m
    · intro z hz
      obtain ⟨band, small⟩ := onTrack hz
      change Fuzzy _ (2.5 * manifest.d.Hdiam) at small
      exact c.scan_slant band (small.trans (.of_le (mul_le_mul_of_nonneg_right
        (by norm_num) Broadcast.diam_pos.le))) (slit z hz)

public theorem light_provider [G.Calendar] [G.Fares] : Light where
  weather := by
    intro _ _ _ _ _ id hi
    have ht : (Season.active 1).Valid := ⟨le_rfl, by norm_num⟩
    have l := Docket.honest.insured.festival.stage.outfit.fly.ladder (r := 1) ht
    exact {
      shelter := ⟨l.plan, l.from_warm⟩
      windage _ k := (invoke hi k.1 ht k.2).2 rfl
      mist _ k t := (invoke hi k Season.warm_valid t).1 rfl
    }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Join.light_provider

end

variable [TrayBed] [Warden.Next]

/-! ## The join -/

section

variable [Geo.Camera] [Place.Socket] [G.Office] [J.Anchor.Oracle] [J.Trainer.Lease]
  [NomNow] [MixBed] [G.Maker] [Warden.Entry] [Ark.RootTheorem] [LastPlate]
  [Relay.Loom] [Foyer.Seal] [LastBed] [PassPlate] [TrayCoat] [Passport.Still] [Bowl.Serve]
  [T.Fill.Entry] [TurnTheory] [G.Wx.SkyTheory] [ElemTheory] [Warden.RepairTheory]
  [Geo.StaffTheory] [ArcTheory] [Part] [Lease] [Forecast.Ready] [Plate.ShellTheory]
  [Warden.LowTheory] [Foyer.FrameTheory] [Warden.Mix] [Relay.Head] [Passport.Cover]
  [FrontTheory] [Plate.Theory] [Plate.CarryTheory] [Prism]

public theorem patch_provider [Light] [Waxed] : Patch where
  patch := by
    intro _ _ _ _ _ id hi
    -- The warm solution from the chamber.
    obtain ⟨h, sealed⟩ := Waxed.get hi
    let s : Session := {
      down := sessionFloor
      anchor := J.Trainer.Lease.now
      start := h
      eff := fun f => (response id f).eff
      ham := fun f => (response id f).J
      blade := fun f => blade (response id f).J
    }
    -- Join: the chamber will serve the gauges in this session.
    have ready : s.Ready (funding id) :=
      desk_ready (Light.weather hi) (fun _ => rfl) sealed
    obtain ⟨w, clear, charged, light, eq, g, hem⟩ := ready.solve
    refine ⟨w, clear, charged, ?_⟩
    rw [eq]
    exact ⟨light, g, hem⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Join.patch_provider

end

/-! ## The walk out -/

variable [Forecast.Ready] [Warden.Entry] [FrontTheory] [T.Fill.Entry]
  [Relay.Head]

private theorem tide [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Ark.Tide manifest sequel embassy Clip.purse where
  y := rfl
  hall := rfl
  next := rfl
  page := menu_days
  x := scale_days
  dial := dial_days
  merge := final_cadence
  healthy := venue_healthy
  margin := margin
  reef _ := shoal_reef

variable [Warden.LowTheory] [Foyer.FrameTheory] [Plate.ShellTheory]
  [Plate.PeelTheory] [Warden.RepairTheory] [Geo.StaffTheory] [ArcTheory]
  [Ark.RootTheorem] [IntegrationTheory] [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]
  [Plate.CarryTheory] [Plate.Theory] [TurnTheory] [LastPlate] [LastBed]
  [Relay.Loom] [G.Maker] [J.Anchor.Oracle] [J.Trainer.Lease] [Tenderizer]
  [Place.Socket] [Charter] [Docket] [Rise]

/-- From the harbor to the global plate, including spectral control
on the apron. -/
private theorem away [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    {w : Wicket} {down y}
    (clear : w.Clear) (charge : w.bat.Charged sequel Radios.main.venue down)
    (g : ReadyG J.Trainer.Lease.now w.bat.g) (hem : Hem w.bat.g w.P)
    (harbor : Ark.Harbor w.bat sequel embassy y) :
    ∃ v p, Saga.Offer v p ∧ F.Material Clip.purse J.Trainer.Lease.now v p := by
  -- Exit the chamber.
  obtain ⟨k, c, t, plump, candle, payload⟩ := Rise.exit Docket.honest tide charge harbor
  -- Finish the plate.
  have ready : (etude w (k 0) t).Ready :=
    etude_ready clear (plump.fits g.fit 0) candle
  have done := ready.complete open_shutters
  -- Translate out to global earnings; for the prepared spectral
  -- payload, return the phase of our optical play.
  obtain ⟨v, offer, incoming⟩ := Tenderizer.tender g plump (ready.shell done rfl hem)
  exact ⟨v, _, offer, c, incoming, payload _ _ done.wax⟩

public theorem pressed_provider [Geo.Camera] [Patch] [Band.Tempo] [G.Grade] : Pressed where
  offer := by
    intro _ _ _ _ _
    obtain ⟨s, start, continueEra⟩ := Band.Tempo.renew
    obtain ⟨w, clear, charge, light, g, hem⟩ := Patch.patch start
    -- The two chamber solves.
    obtain ⟨k, armed⟩ := G.Grade.earns start charge light
    obtain ⟨y, harbor⟩ := continueEra _ _ charge k armed
    exact away clear charge g hem harbor

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Campaign.Join.pressed_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
