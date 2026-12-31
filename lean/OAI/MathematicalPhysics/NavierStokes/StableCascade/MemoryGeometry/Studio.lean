module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deck


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry

open Analysis.AsymptoticField
open ResponseSwitch (Phase)
open LocalizedVorticity

/-- Additional data used inside the chambers. -/
structure Shuttle (d : Dim) where
  deck : Deck d
  /-- Ignition to writing: the hand-off positions in main. -/
  hand : d.Hand → R3
  /-- Positions to start the spectator writing. -/
  pocket : d.Pocket .spec → R3

class Fleet [Width] where
  shuttle (i : ℕ) : Shuttle (Width.table i)

structure Studio (d : Dim) where
  x : Root
  s : Capstan
  manifest : Manifest d
  extra : Shuttle d

namespace Root

variable (x : Root)

abbrev active : Phase → ℝ
  | .late => x.Em
  | .early => x.Eo

def offset (b : Station) (k : ℕ) : R3 :=
  WithLp.toLp 2 fun _ => x.h (x.E b) * (128 * x.N') * k

def paint {d : Dim} (b : Station) (j : d.Paint b) :=
  x.raw j.2 + x.offset b (j.1.val + 1)

/-- Seat after assignment. -/
abbrev afterSeat := Metric.closedBall x.recipient (x.W * x.margin ^ 200)

end Root

namespace Studio

abbrev current [Scale] [Params] [Width] [Rental] [Roster] [Fleet]
    (i : ℕ) : Studio (Width.table i) where
  x := Root.system i
  s := Rental.load i
  manifest := Roster.manifest i
  extra := Fleet.shuttle i

variable {d : Dim} (T : Studio d)

abbrev caps (p : Phase) := T.s.caps T.x p
abbrev reel (p : Phase) := T.s.reel T.x p

abbrev deck := T.extra.deck

abbrev active (p : Phase) := T.x.active p

/-- Seat for ignition (also exit and part of entry). -/
abbrev seat : Phase → Set R3
  | .late => T.x.afterSeat
  | .early => (T.caps .early).pay.seat

/-! ## Board positions -/

abbrev start := T.manifest.start T.x
abbrev finish := T.manifest.finish T.x
abbrev scan := T.manifest.scan

abbrev spent (i : d.cell .sign) := T.finish .late (.inl i)

/-- Entry → ignition (cargo cut). -/
abbrev ain : (p : Phase) → d.Cargo p → R3
  | .late => fun i => T.finish .late (.inr i) + (T.x.recipient - T.x.donor)
  | .early => fun i => T.finish .early (.inr i)

abbrev sign (i : d.cell .sign) := T.start .late (.inl i)

abbrev corn : d.Corn → R3 :=
  Sum.elim (fun i => T.start .late (.inr i)) (T.start .early)

/-- Ignition → exposure. -/
abbrev husk : d.Husk → R3 :=
  Sum.elim T.sign T.corn

abbrev gr : d.GR → R3 := T.x.gr

/-- Ignition → writing. -/
abbrev hand := T.extra.hand

abbrev pocket := T.extra.pocket

abbrev paint (b : Station) : d.Paint b → R3 := T.x.paint b

end Studio

/-!
## Wards for isolated work

Paid stages exposed in a ward come with a payment for the given
region in chamber coordinates. These allow, for instance, work at
one writing station while occupants wait at the other. Not intended
as a disjoint family (the detector is near the ordinary station);
combiners check the needed separation.

These regions themselves are not meant to determine any particular
aperture, placement, seat in a locally shifted rig, etc.
-/

namespace Root

variable (x : Root)

/-- Emitter exposure. -/
def exposure := Metric.closedBall (x.recipient + x.ρ • x.hub 1) (x.e 259)

/-- Detector. -/
def glass := Metric.closedBall (x.cGR • (unitVec 0 : R3)) (x.e 259)

/-- Writing stations. -/
def easel (s : Station) := Metric.closedBall (x.center s) (x.e 245)

end Root

namespace Studio

variable {d : Dim} (T : Studio d)

structure Inside : Prop where
  seat (p : Phase) : T.seat p ⊆ (T.caps p).pay.seat
  exposure : T.x.exposure ⊆ T.seat .late
  glass : T.x.glass ⊆ T.seat .early
  easel (s : Station) : T.x.easel s ⊆ T.seat .early

end Studio

class Warded [Scale] [Params] [Width] [Rental] [Roster] [Fleet] : Prop where
  inside : Ev i, (Studio.current i).Inside

end StableCascade.MemoryGeometry

end

end OAI.MathematicalPhysics.NavierStokes
