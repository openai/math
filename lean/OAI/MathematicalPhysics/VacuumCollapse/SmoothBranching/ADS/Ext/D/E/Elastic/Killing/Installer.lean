module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealTagging
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Deposit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Installing the Killing loom

We apply the deposit process at a loom node, using a wage show.
Its validity, admission and clasp provide the support and regularity
setting; the Guide the geometry, exact nominal metric, and the passing
battery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

section

open ZoomCalc Place Engine Engine.Kiln Engine.Aurora Elastic

variable [Request] [Design] [Forecast] [E.Size] [Socket]
variable [ArcTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory] [EE.Theory]
variable [ElemTheory] [FourierTheory] [GenericTheory] [IntegrationTheory] [Geo.Locate]

section
variable [Zoom]

private theorem install {b : Book} {o : Office b} {n}
    (width : o.wide = Campaign.width b.yr) (mz : b.mz ≠ 0)
    (g : Ground o n) : ∃ S, Loom o n S := by
  refine ⟨g.act.slack, ?_, ?_⟩
  · intro h p hh hp
    apply (g.act.posterior mz (price_vault g.pos) hh p hp).mono
    rw [width]
    have : 8*b.i 2 + 4*Campaign.width b.yr ≤ fee b := by eprice [g.pos]
    linarith only [this]
  · intro f q h fixed qp
    have k : Deposit o n f := ⟨h.cabin, h.supp, h.host, h.real, h.off, fixed⟩
    obtain ⟨s, load⟩ := g.load k qp
    obtain ⟨U, r, a, b', c, d, cost, get⟩ := load.packet g.toBank k
    refine ⟨U, r, a, b', c, d, cost.mono ?_, get⟩
    unfold beat handle
    rw [width]
    have : b.pp (wage n).t + 10005*Campaign.width b.yr ≤ fee b := by
      eprice [g.pos, (Book.pp_range g.pos g.latch.valid.range).2]
    linarith only [this]

end

open Elastic.Symbol G.Head T.Glide

variable [PocketTheory] [Touch.Battery] [Power]
variable [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [Geo.Camera] [G.Bank] [Charter] [Calder] [World] [ClaspTheory]

theorem buildTheory : Theory := by
  constructor
  intro _ i z o ok n pos kind
  have h := ok.package.guide
  have lens := ok.package.authentic.lens
  obtain ⟨_, _, r⟩ := h.sprite
  have f := r.tariff.f
  have v : (wage n).Valid (program i) :=
    Age.wage_valid pos (Nat.le_of_lt_succ n.date.isLt) _
  have late : (wage n).stage = .late := v.late.mpr pos
  have vs := v.showing f o.toJar
  have geom := lens.geometry
  have c : Costume o n := {
    aperture := geom.aperture
    reg := h.ready.regular
    width := h.ready.width
    admission := ok.package.authentic.admission vs.sound
    valid := v
    wide := by
      rw [h.width, h.ready.width]
      change 500*Book.fare i.y ≤ _
      rw [Book.fare]
      eprice [i.y.pos] }
  have day : Day o (wage n) := {
    good := c.good h.touched
    spin := c.spin
    admission := c.admission
    late := late
    dx := (ok.hot.room (l := .bare) vs Season.warm_valid).dx
    pose := c.pose }
  apply install h.width h.ready.mz_pos.ne'
  exact {
    day := day
    act := ⟨day.good, fun hx a =>
      Matrix.ext (h.legacy.venue_exact a _ (Lookup.lit_halo geom.aperture hx))⟩
    latch := ok.clasp.latch v late
    read := r.read.toReadable
    nz := c.reg.a.pos.ne'
    loom := (Ground.route kind).2.2
    venue := r.toVenue
    meter := r.meter
    geom := geom
    cheap := by linarith only [c.cheap, r.tariff.w]
    pos := f
    kind := kind
    pin := ok.clasp.pin
    vault := ok.awning.vault
    reaches := ok.awning.reaches
    yaw := by
      obtain ⟨F, l, e⟩ := lens.yaw
      have k : IntK (-1) := IntK.one.neg
      refine (l.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.pair (.const (-1))))
        (fun _ _ => k)).congr fun d hd => ?_
      simpa [Function.comp] using e d.1 d.2 _ k (.inr hd)
    dance := fun d => dance_yaw c.reg geom r.toVenue h.ready.time_pos.ne' d
    probe := c.probe }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Elastic.Killing.buildTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing
