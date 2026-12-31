module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tripod
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ore.Metal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Link.Seat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Done.Adjust
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Gauge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

public section

noncomputable section
set_option autoImplicit false

/-! ## Mounting on a tripod -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tripod

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Podium _root_.Filter Supply PinBroker

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I : Type} {U : UFrame I} {α : Preamble W} {b : Hop α U}
    (t : Tripod b)

lemma adjustable (ex : W.Executed) (hb : b.OK) : t.link.Adjustable :=
  (ex.seal.fly (Finset.Subset.refl _) (hb.illumination.fly α.pole.good)).adjusts W.routes

lemma held (hb : b.OK) {E : Face} (ne : E.Nonempty) (sub : E ⊆ α.b.union) :
    t.link.Held g.dimensions E := by
  have air : t.link.Air g.dimensions E := hb.leg.air ne sub
  refine ⟨air,t.link.matches_of_alike (aux := fun q => W.foundry.aux q)
    (fun _ _ => rfl) (fun _ _ => rfl) air.links ?_⟩
  refine payment_eq (W.gFuel _ _ _ _) (W.rFuel _ _ _) (b := b.f) ?_
    hb.leg.departs hb.leg.arrival air.links.tray sub
  rw [hb.illumination.good.ref]
  exact .of_forall fun i =>
    ⟨b.x.l.lag i,fun j => (zero_add _).symm, α.b.atTurn_colors _⟩

lemma beside (hb : b.OK) (d : Bool) :
    t.link.Beside g.dimensions g.clock.totalDim (α.panel d) (α.panel (!d)) := by
  suffices h : t.link.Beside g.dimensions g.clock.totalDim (α.panel false) (α.panel true) from
    by cases d; exact h; exact h.flip
  have x : α.b.face.Nonempty := ⟨_,α.b.hub_mem⟩
  have y : α.b.twin.face.Nonempty := ⟨_,α.b.twin.hub_mem⟩
  exact {
    xseat := ⟨t.held hb x α.b.sub_union, ⟨α.b.slots, α.b.light_eq⟩⟩
    yseat := ⟨t.held hb y α.b.twin_sub_union, ⟨α.b.twin.slots, α.b.twin.light_eq⟩⟩
    ne := (Nat.lt_succ_self _).ne
    joint := t.held hb (x.mono α.b.sub_union) (Finset.Subset.refl _) }

lemma whole (hb : b.OK) : t.link.scope.Whole :=
  (t.beside hb false).joint.air.tailwind.whole

lemma quarry [Base.HaveDual] [W.B.Valid] : Arch.Quarry t.a.br :=
  Arch.Ore.product_quarry W.T α.s.Axis (W.lock g.S₀) (W.gdress g.S₀ α.s) _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tripod
