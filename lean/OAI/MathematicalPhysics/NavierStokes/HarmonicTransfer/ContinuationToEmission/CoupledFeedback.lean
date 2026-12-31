module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Note
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AtWork
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadoutAndReference
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TracesAtFlatCylinder


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ContinuationToEmission

open Analysis.AsymptoticField ThroughLayer
open scoped FastPack

variable [Scale]

/-- Times used when matching on the pre/emission overlap. -/
abbrev seamTimes : Set 𝓡 := {t | Early t}

variable [Capacity]

/-- Inputs, including those depending on a trial grating. -/
class Prelude where
  /-- Pre solver input. -/
  wind : Note → FocusingFixedPoint.Wind
  /-- Old raw pressure defect. -/
  defect : Note → FocusingFixedPoint.Sea
  /-- Base fields on last interval. -/
  ebase : Note → Base timeTile
  /-- Weight in string force, on last interval. -/
  weight : Note → physS.FVol

/-- Additional outputs beyond prelude and selected grating. -/
class EmissionFeedback where
  emission : Call → State timeTile
  full : Call → State Segment.full.tile
  fullBase : Call → Base Segment.full.tile

variable [Prelude]

/-- Corresponding base fields on pre. -/
abbrev Prelude.base (n : Note) := (wind n).front.base

variable [Vacuum] [Layout] [FocusingFixedPoint.Nominal]

section
variable [LayoutBounds] [Birth] [AxisymmetricTransport]
open Prelude

/-- Admissible inputs. In particular the `boost` injected in pre is tied,
on the emission seam, to the trial grating parameter of `Note`. -/
structure Supplies (n : Note) : Prop where
  good : (wind n).Good
  gap : Packet.Sync FocusingFixedPoint.join (wind n).old.gap (Packet.red (defect n))
  injection (b i) : Packet.Sync seamTimes ((wind n).boost b i)
    (if b = .core ∧ i = .rc then born n.gr else 0)
  shallow : VacuumFeedback.Shallow (ebase n)
  base : Base.Sync seamTimes (Prelude.base n) (ebase n)
  weight (b i) : TrackFit .wide (track b i) (weight n b i) (scalePowerNorm (-2))
  weight_sync (b i) : TrigonometricField.Sync seamTimes
    (FocusingFixedPoint.play ((wind n).front.weight b i))
    (Prelude.weight n b i)

/-- Input law, given before constructing `EmissionFeedback`. -/
class PreludeOK [Params] : Prop where
  supplies : ∀ n ∈ noteSet, Supplies n
  wind : RigOn Prelude.wind noteSet
  defect : RigOn Prelude.defect noteSet
  ebase : RigOn Prelude.ebase noteSet
  weight : RigOn Prelude.weight noteSet

end

variable [FocusingFixedPoint.Solver]

/-- Run the pre solver (including the continuing defect). -/
abbrev Prelude.state (n : Note) := (wind n).new.state (FocusingFixedPoint.cut * defect n)

variable [ThroughLayer.Tune] [EmissionFeedback]

namespace EmissionFeedback

def state : (s : Segment) → Call → State s.tile
  | .pre => fun c => Prelude.state (Tune.note c)
  | .full => full

def base : (s : Segment) → Call → Base s.tile
  | .pre => fun c => Prelude.base (Tune.note c)
  | .full => fullBase

abbrev ebase (c : Call) := Prelude.ebase (Tune.note c)

end EmissionFeedback

/-- Verification claims on a segment. Where pre is already verified,
full is as well. -/
structure Along
    (p : State Segment.pre.tile) (a : Base Segment.pre.tile)
    (s : Segment) (x : State s.tile) (b : Base s.tile) : Prop where
  conforms : x.Conforms b
  region {u} : p.Local a u → x.Local b u
  layer : x.LayerOK
  rate : x.LayerRate
  gauge : Gauge.Ask .pre p.wall a → Gauge.Ask s x.wall b

variable [Meters] [Shade] [ElasticDrive.Demand]
open EmissionFeedback

/-- Bridge for one call.

* Seam convention: pre can differ from full on the non-Early part of its
  interval. Emission (the last interval) must match full everywhere on its
  interval.
* Last clause: readout constraint on the inner flat-wall datum. -/
structure Solves (c : Call) : Prop where
  pre : State.Sync seamTimes (state .pre c) (state .full c)
  preBase : Base.Sync seamTimes (base .pre c) (base .full c)
  emit : State.Sync Set.univ (emission c) (state .full c)
  emitBase : Base.Sync Set.univ (ebase c) (base .full c)
  before : (state .pre c).Before
  weight : (emission c).weight = Prelude.weight (Tune.note c)
  along (s) : Along (state .pre c) (base .pre c) s (state s c) (base s c)
  last : Last (emission c) (ebase c)
  reads : Rectification.Reads ((emission c).wall.flat (ebase c) .inner)
    (ElasticDrive.Demand.target + c.target)

/-- Output law including analytic dependence on call parameters. -/
class BridgeOK [Params] : Prop where
  solves : ∀ c ∈ callSet, Solves c
  state (s) : RigOn (EmissionFeedback.state s) callSet
  base (s) : RigOn (EmissionFeedback.base s) callSet
  emission : RigOn EmissionFeedback.emission callSet
  ebase : RigOn EmissionFeedback.ebase callSet

open VacuumFeedback

/-- Auxiliary link for more precise comparisons on the emission slab.
In particular one may compare against narrower-width reference solutions
via this release. -/
class FromWork [Params] [Challenge] [AxisymmetricTransport] [Release] : Prop where
  produced : ∀ c ∈ callSet,
    ∃ x : Source, x.Good ∧ VacuumFeedback.Close x (ebase c) (emission c)

end HarmonicTransfer.ContinuationToEmission

end

end OAI.MathematicalPhysics.NavierStokes
