module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Admit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Booking

/-!
# Far fleet mood
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

namespace Pass

variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (t : AlleyTerrain (W.scope p.v.d hq))
variable (N : W.FarFleet)

/-- The far meeting, sharing year wires with the remote fleet.
The climate chart is an independent choice, not in general the near chart! -/
abbrev reach : Mood W (fun _ : I => W.remote) where
  toSignal := p.signal W hq t
  run := (N.voyage x p.v hq).far

abbrev farRun := (N.voyage x p.v hq).far

end Pass

namespace Pass


variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀)
variable (U : UFrame I)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (t : AlleyTerrain (W.scope p.v.d hq))
variable (L : Daylight g.setup) (c : County g W.T.K I)
variable (s : Sign) (fc : Col → g.clock.Color)
variable {W p hq U x t L c s fc}
variable (h : p.Books W hq U x t L c s fc)

variable (N : W.FarFleet)

lemma reach_alley :
    Alley p.v x Sigma.fst (p.farRun W hq x N).site :=
  far_alley ..

variable (e : p.Hot (slotPrice g L W.scope) U c x s fc)
include e

lemma Hot.reach_fitting :
    Terrain.Fitting ((p.farRun W hq x N).during U) x.shape (p.farRun W hq x N).site :=
  far_fitting _ _ _ _ e.swing rfl

variable [VelocityKit.{0}]

lemma Hot.reach_works (prep : N.Prepared W.good W.f.tuner) :
    (p.farRun W hq x N).Works U :=
  far_works prep e.swing

end Pass

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
