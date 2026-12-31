module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Dialtone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations

/-!
# Pose paths at dawn

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}

set_option backward.isDefEq.lazyProjDelta false

open Supply Telemetry

variable {α : Preamble W} {e : Ephemeris α} {L : Daylight g.setup}

lemma daypath (h : e.Accepted L) {v : α.Pose} (hv : (α.origin 1).Valid v) :
    Paths e v where
  up := h.rooted.ru
  seat b := ⟨(h.rooted.ready b false).l,(h.addresses.r b false 1 one_pos).left hv⟩
  hall b := ⟨(h.rooted.readyHall false).l,(h.addresses.hall b false 1 one_pos).left hv⟩
  inc b b' i := (h.traffic.rise b b' i false 1 one_pos).left hv
  hop ok := (h.traffic.fly ok false 1 one_pos).left hv
  sweep ok := (h.traffic.sample ok false 1 one_pos).left hv

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
