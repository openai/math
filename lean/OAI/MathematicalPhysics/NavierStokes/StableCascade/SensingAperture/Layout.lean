module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Challenge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Cues
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl PacketTravel
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

namespace Layout

/-- Position in aperture label coordinates of a site. -/
def bearing (s : AsymptoticVector3) : AsymptoticVector3 := axes *ᵥ aim ratio s

def dBearing : AsymptoticMatrix3 := axes * Matrix.diagonal ![1, 1, ratio⁻¹]

/-- Cell vectors to aperture label vectors, after factoring out scale. -/
def anisotropy : AsymptoticMatrix3 :=
  rSide • (dBearing * (slope (some 0))⁻¹)

variable [FarApart]

/-- Cue at aperture label `z` is booked for travel at site `s`. -/
structure Aligned {C : SimultaneousObservation.Params} (c : Cues C)
    (z : AsymptoticVector3) (i : Fin 3) (s : AsymptoticVector3) : Prop where
  site : s ∈ abroad (some i)
  label : bearing s = z
  agree : ∀ {l : Lease} {T : Tickets} {F}, l.Valid → l.X = move F → T.Aperture F →
    ∀ {g}, (g = Leg.sail ∨ g = Leg.issue) → ∀ {t}, t ∈ g.full → t.col ∈ times →
      (T.side g i).pos t s = rSide • (axesᵀ *ᵥ l.X t.col z) ∧
      (T.side g i).arm (some i) t s = rSide • (axesᵀ * c.frame l z t.col)

end Layout

open MemoryGeometry RegularStages Layout

namespace Layout

def target (s : RepresentativeSequence R3) : AsymptoticVector3 :=
  bearing (fun j => DCol.lift (fun i => s i j))

variable [Width] [Width.Poly] [Width.Sized] [FarApart] [Roster]

abbrev scan (i : ℕ) (j : ca.Row i) : Fin 3 :=
  (Roster.manifest i).scan ((Width.table i).receiver j)

abbrev lane (i : ℕ) (j : ca.ColIx i) : Fin 3 := ((toColumn i).symm j).1

abbrev rx (i : ℕ) (j : ca.Row i) : R3 :=
  (Roster.manifest i).label .late ((Width.table i).mic j)

abbrev tx (i : ℕ) (j : ca.ColIx i) : R3 :=
  (Roster.manifest i).label .late ((Width.table i).sign (lane i j) ((toColumn i).symm j).2)

end Layout

variable [Width] [Width.Poly] [Width.Sized] [FarApart] [Roster]

/-- Aperture cues determined by the roster. Receiver triplets use
three scan tags; emitter triplets use three lanes. -/
def cues : Cues ca where
  H := Deletion.H
  axes := anisotropy
  rx j := target fun i => rx i (reprSeq j i)
  tx j := target fun i => tx i (reprSeq j i)
  rx3 r := Ev i, ∀ t, scan i (reprSeq (r t) i) = t
  tx3 r := Ev i, ∀ t, lane i (reprSeq (r t) i) = t

namespace Layout

/-- Interface delivered in `Transfer`. -/
class Sound : Prop where
  clustered : cues.Clustered
  mic j s : VRep (fun i => rx i (reprSeq j i)) s → Aligned cues (cues.rx j) 0 s
  sign j s : VRep (fun i => tx i (reprSeq j i)) s → Aligned cues (cues.tx j) 1 s

end Layout
end StableCascade.SensingAperture

end

end OAI.MathematicalPhysics.NavierStokes
