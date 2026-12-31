module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Logbook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Movement

/-!
# A lane voyage

Start at the slow station after crossing. Ride the selected
ribbon and get to all rows of the fast sample. This is only the
relocation: the wage bill and the Era receipts have their own
developments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Mountain

namespace Lane
variable {α : Preamble W} (L : Lane α U V)

/-- Voyage from the slow station to all rows of the sample. -/
abbrev voyage (r : L.Layout) :
    Voyage (α.rCrew _) (U.bind fun _ => V) L.pad.data (α.rCrew _) (reel U V) L.fast.data :=
  Voyage.mail (α.rCrew _) (reel U V) r.route .a

variable {L} {r : L.Layout}

lemma lit (h : L.OK) (hr : L.Valid r) (N) (i) :
    α.Lit N L.x (r.route.pack i) :=
  (h.hop.bright N).also ((fits h hr).ok i)

lemma inc (h : L.OK) (hr : L.Valid r) {i j} (e : Camp.Leg i j) :
    α.Inc L.x (r.route.pack i) (r.route.pack j) :=
  (fits h hr).inc e

lemma OK.row (h : L.OK) (N i) :
    α.Lit N (L.w i).glow (α.seat (L.tape.strip i)) :=
  Preamble.lit (h.strips i N)

lemma OK.sweep (h : L.OK) (N) : (α.sweep L.tape).OK N :=
  Preamble.sweep_ok (h.plays N)

end Lane
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
