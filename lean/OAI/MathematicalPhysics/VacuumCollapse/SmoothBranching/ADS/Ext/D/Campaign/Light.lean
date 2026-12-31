module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join.Air
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Plump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.GradeFestival
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Saga

/-!
# Calling the axial chamber

For a concrete era: testing gauges against the chamber's idle
programs (`Light`), the warm solve (`Waxed`), joining (`Patch`) and
translation out of the chamber to global earnings (`Tenderizer`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Stage Silo E E.Engine Join

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Cast] [Radios] [Size] [Network] [Geo.Camera]

namespace Join
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

abbrev funding (i : Office.Seed annual) : K → Erase.Token :=
  fun v => embassy.receipt (embassy.base i) (Sky.rest v)

abbrev response (i : Office.Seed annual) (f : Gauge) :=
  embassy.run f (embassy.base i)

abbrev sessionFloor : roof := G.Wx.down manifest.y manifest.reel 1

end Join

variable [Place.Socket] [G.Office]

class Light : Prop where
  weather [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {id} : embassy.Identity id →
    DeskOK sessionFloor (funding id)
      (fun f => (response id f).eff) (fun f => (response id f).J)

variable [J.Anchor.Oracle] [J.Trainer.Lease] [NomNext] [MixBed]

class Waxed : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {id} : embassy.Identity id →
    ∃ g, Wax.Sealed Scenario.hall manifest.y sequel NomNext.g MixBed.g J.Trainer.Lease.now g
      (embassy.run (turnBed g) (embassy.base id)).eff
      (fun a => Radios.setback a (turnBed g a))

variable [LastBed] [LastPlate]

class Patch : Prop where
  patch [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {id} : embassy.Identity id →
    ∃ w : Wicket, w.Clear ∧ w.bat.Charged sequel Radios.main.venue sessionFloor ∧
      w.bat.Light sequel (response id w.bat.g).eff (blade (response id w.bat.g).J) ∧
      ReadyG J.Trainer.Lease.now w.bat.g ∧ Hem w.bat.g w.P

variable [Relay.Press] [T.Disk.Engine] [Geo.Widget] [Relay.Head]
  [RSky.Lamp] [Pen.Press] [Pen.Chief] [Relay.Loom] [G.Maker]

class Tenderizer : Prop where
  tender [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {g k c p} :
    ReadyG J.Trainer.Lease.now g →
    Plump Clip.purse Radios.main g k c →
    FitShell g (k 0) p →
    ∃ w, Saga.Offer w p ∧ F.Incoming Clip.purse J.Trainer.Lease.now w c

omit [Relay.Loom] [Size] [Network] [Geo.Camera] [Place.Socket] [G.Office]
  [J.Anchor.Oracle] [J.Trainer.Lease] [MixBed] [LastBed] [LastPlate] [G.Maker]

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem Plump.fits {g k cast} (p : Plump Clip.purse Radios.main g k cast)
    (h : Fits g) (t) : Fits (k t) where
  joint := by
    refine ⟨p.uniform.lifts.comp (.pair (.const t) .id) (Set.mapsTo_univ ..), ?_⟩
    intro z u hu hz
    exact p.uniform.hol (t, z) ((Arc.const t).pair hu)
      (fun _ s => High.pair (by simp) (hz s))
  price a := (p.close t a).mono (by
      change feeBed ≤ aheadDay.x * today.page.v 233.38
      fare) |>.sub_trans (h.price a)
  real := p.real t
  symm := p.symm t
  beat ha b := p.beat t _ b ha
  shift ha b := p.turn t _ b ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
