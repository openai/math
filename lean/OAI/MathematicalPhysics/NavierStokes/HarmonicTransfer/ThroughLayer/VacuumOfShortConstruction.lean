module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.ShortMid
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Feedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChangeInIncidentPotentials
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index

/-!
# Vacuum of the short construction

Interfaces for assembling the physical archives and reading off the jet
(Paper II A16).

* `ShortWorld`: the vacuum fixed point, in particular enabling
  exterior rates and comparison to the bore velocity.
* `ShortSeam`: the short-time continuation of the long flight;
  includes decomposition by jump change.
* `ShortJet`: desired regular jet near the end of the evolution.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField
open scoped FastPack
variable [Scale] [Capacity] [Params] [EmissionCurve] [Short]

section
open Gauge Schwarz
variable [ExRad] [Maker] [Inflator] [Register] [Harp]

/-- Self-field changes from the cylinder at our request. -/
abbrev Short.selfChange (r : Request) := correction (Harp.call r)

structure Short.Witness (r : Request) (e : EchoEnd) : Prop where
  inlet : Inlet (Short.selfChange r) e
  jump (s) : Short.jump s r = patch (Short.selfChange r) e s
  world : WorldFit (Short.selfChange r) e
  tell (l) : ∀ t ∈ timeTile.dom, (Harp.tone r).tell l t =
    r.slow.report l t + telling (Short.selfChange r) e l t

class ShortWorld : Prop where
  witness {r : Request} : r.OK → ∃ e, Short.Witness r e

end

section
open FiberEquations ChamberSolution
variable [FarApart] [CylinderEvolution.Route] [Tune] [Harp]

abbrev Short.older (r : Request) := CylinderEvolution.scroll (Harp.note r)

abbrev Short.addendum (s : Segment) (r : Request) : Addendum s.skin := jump s r

class ShortSeam : Prop where
  seam {r : Request} : r.OK → ∀ s : Segment,
    SameStory s.overlap (Short.book s r) (Short.older r).story
  play {r : Request} : r.OK → ∀ s,
    (Short.scroll s r).Play (Short.addendum s r) (Short.older r)
      freeze freezeSpeed (r.slow.change s)

end

variable [Shade] [ElasticDrive.Demand]

/-- On the last subinterval
(when the old stage contributes no frozen velocity), take:

* exterior correction velocity, evaluated where we sample;
* regular incident contribution;
* boost for the frame moving with the sampler
  (contributes to the vertical constant coefficient).

This gives the prescribed regular jet. -/
class ShortJet : Prop where
  emits : ∀ r ∈ requestSet, ∀ l, ∀ t ∈ timeTile.dom, -emissionTimescale/2 ≤ t →
    cre (observe degree (fun x => (EmissionCurve.sea t x (Short.jump .full r)).2)
      ((-(t * U)) • asymptoticUnitVec 2) l) +
      cre (r.slow.report l t) +
      (if l.i = 2 ∧ l.k = 0 then U else 0) =
    cre (Shade.bias l t) + cre ((ElasticDrive.Demand.target + r.target) l t)

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
