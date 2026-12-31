module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Festival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Reed
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Certify
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tarmac

/-!
# Plaza lights

Activation of a Playbill at its test cone; old year Day credentials
carry the plate fare bounds and the old cabin too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory DG Emission Lab Probe
open PIT Supply Place Display Alps Coat

set_option backward.isDefEq.lazyProjDelta false

theorem plazaKit [CastLaw] [CanvasLaw] [Test.RFLaw] [SealLaw] : PlazaKit where
  covers := Face.window_covers
  plaza := by
    intro I M f P b h e
    have := h.rich.finite
    have v := h.valid
    have t : Tested (P.scene f.cone) := ⟨_,v.bench .direct⟩
    refine ⟨v.ready,t,v.ready.seated .direct,v.tiny .direct,?_⟩
    intro d r k G i
    refine ⟨t,(h.feeds .direct k).pre i,?_⟩
    have H := k.high h.toStocked (e ▸ f.window_enters)
    exact fun x => H _

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}

variable {z : Cache k n T}

lemma Orchestra.frost [WickKit] [DayLaw] [Bare.Hand]
    {f} {g : x.Crossing f} (h : Orchestra k n T g)
    (p : Program x.S f) (b : Bound z p.tablet) :
    Frost x p.tablet := by
  obtain ⟨D,a⟩ := h.concordant.age
  have clear := a.clearView
  have w : (x.plot p.tablet.d.f).Polished p.tablet.d.f.cone _ := a.polished
  refine ⟨w,h.tuned.prepared,clear.glass,⟨?_⟩⟩
  intro i t l
  exact clear.bounded (b.valid.valuable w.toSetup b.valid.calibrated.accepts
    (by exact le_refl _) w.basic.heading (x := i) l)

end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
