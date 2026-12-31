module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Preamble.Revel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ribbon

/-!
# The final pair of stations

Horizontal lane used in the yearly wage itinerary. At the two
stations we have a bare flight, as well as the twin-sector
calibration. At the R-end the secondary visit has been dropped;
the slow pad can be connected by an increasing-time ribbon
to a sample pad with both visits available in each row.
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


open Supply Emission

variable {α : Preamble W}

/-- Flight stations. -/
structure Hop (α : Preamble W) (U : UFrame I) where
  x : α.Glow I
  f : mainU.Branch U
  h : I → α.s.Packet → TimeGroup W.T.K
  pad : W.Rgov.Pad U

abbrev Hop.OK (b : Hop α U) := α.Route b.x b.f b.h b.pad

def Hop.shift (b : Hop α U) := α.traffic.fly b.f b.h

lemma Hop.OK.seated {b : Hop α U} (h : b.OK) (N) :
    Seated α.b N b.x b.pad :=
  ⟨h.illumination.good,h.illumination.late _,h.leg.arrival⟩

structure Lane (α : Preamble W) (U : UFrame I) (V : UFrame J) extends
    Hop α (U.bind fun _ => V) where
  p : I → Aero.Pole g W.T.K
  w (i) : Wave g α.s α.q (p i).d J
  tempo : Tempo V
  data : (W.Rgov.script.theme (Σ _ : I, J)).Records

namespace Lane
variable (b : Lane α U V)

def tape : α.Roll U V :=
  ⟨b.x,fun i => (b.w i).glow,b.tempo,b.data⟩

abbrev fast := b.tape.pad

structure OK : Prop where
  hop : b.toHop.OK
  plays (N) : b.tape.Plays N
  time : b.pad.tempo ≤ b.fast.tempo
  rows (i) : (b.w i).OK V

  strips (i N) : Seated α.b N (b.w i).glow (b.tape.strip i)

abbrev Layout := Ribbon α.b.union b.pad b.fast
abbrev Valid (r : b.Layout) := r.OK (W.Rgov.rPatch b.x.land (b.x.pal α.b))

variable {b}

lemma OK.layout [Theme.GrowLaw] (hb : b.OK) :
    ∃ r, b.Valid r :=
  Ribbon.make (Mountain.can (hb.hop.leg.right.sunrise _))
    (hb.hop.seated 0).apt (hb.plays 0).seated.apt hb.time

lemma fits (hb : b.OK) {r} (hr : b.Valid r) :
    r.route.Fits b.f ⊤ ⊤ (α.G.gPatch (α.b.both _))
      (W.Rgov.rPatch b.x.land (b.x.pal α.b))
      b.shift.cable ((spur α.hall).pack α.b.union) :=
  hr.fits hb.hop.leg

lemma sent (hb : b.OK) {r} (hr : b.Valid r)
    (up : RUp W.Rgov (W.bg.fuel g.setup))
    {E} (ne : Finset.Nonempty E) (le : E ⊆ α.b.union) :
    r.route.Sent b.shift (reel U V) (α.G.coupon _) (W.Rgov.coupon _) g.dimensions E
      ((spur α.hall).pack α.b.union) 1 where
  toStamp := (fits hb hr).stamp (hb.hop.leg.crossing ne le)
  choir := (hb.plays 0).choir up ne le

end Lane


namespace Preamble

variable (α U V)
    {Δ : Type} (D : UFrame Δ)
    (p : J → Aero.Pole g W.T.K)
    (ws : ∀ j, Wave g α.s α.q (p j).d I)

def lane : Lane α (headF V D) (cupF U) where
  x := (timing ws Δ).glow
  f := tableBranch U V D
  h := (timing ws Δ).wind
  pad := tableSlow U V D α.traffic α.b ws
  p i := p i.2.2
  w i := (ws i.2.2).cup
  tempo := cupTempo U
  data := (tableTape W.Rgov U α.b V D ws).data

lemma lane_ok [CableKit] [StandardLaw]
    (hu : α.traffic.Open g.S₀) (hr : RUp W.Rgov (W.bg.fuel g.setup))
    (hg : GUp α.G (W.bg.fuel g.setup) α.s)
    (hw : ∀ j, (ws j).OK U) (hf : ∀ j, (ws j).Fits α.b) :
    (α.lane U V D p ws).OK := by
  have t := table_reunion hw hf hu hr hg α.short α.pole.good V D
  exact ⟨t.toJourney,tableTape_plays hw hf hr α.short V D,t.le,
    fun i => (hw i.2.2).cup,
    fun i => (hw i.2.2).seated_cup (hf _) hr α.short⟩

end Preamble
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

