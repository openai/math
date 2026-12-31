module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack Pointwise

variable [Scale]

section
open Cap
variable [Capacity] [Challenge]

namespace ElasticDrive

/-- Radius of adjustment. -/
abbrev limit : 𝓡 := cpowN (-1e8)

/-- Feed and goal *adjustment* (not the whole goal). -/
abbrev Request := Duo (Feed × Goal)

def requestBox : Set Request :=
  duoSet fun w => {d : Feed | d.OK w ‖limit‖} ×ˢ (limit • goalBox w)

abbrev Request.OK (q : Request) : Prop := q ∈ requestBox

/-- Argument at a particular width. -/
def Request.arg [Demand] (q : Request) (w : World) : Feed × Goal :=
  ((q w).1, Demand.target + (q w).2)

/-- Full engine solver. -/
class Playbook where
  run : Request → Duo State

export Playbook (run)

variable [Playbook]

/-- States delivered by the full engine. -/
def Full (s : Duo State) : Prop :=
  ∃ q : Request, q.OK ∧ s = run q

/-- Provides basic controls (without needing the full solution laws in scope). -/
class Service : Prop where
  rig : RigOn run requestBox
  feed {q : Request} (hq : q.OK) (w) : (run q w).feed = (q w).1

end ElasticDrive

namespace FastPack

fast_stage ElasticDrive.Request

end FastPack

end

variable [Challenge]

/-!
## Full engine update on a pair-domain

These are the hypotheses needed to solve in the wake. The analytic
bounds are intentionally loose; derivative gains are treated separately.
-/

namespace FastPack

fast_stage (Duo ElasticDrive.Input)
fast_stage (Duo ElasticDrive.Rows)

end FastPack

namespace ElasticDrive
open Packet Set

/-- Paired box from single-width input admissibility. -/
def inputBox : Set (Duo Input) :=
  duoSet fun w => {i | i.OK w}

/-- For the full update we use the *weaker* box (that of the masked
update; e.g., without axial gain in g in the wake). -/
def rowBox : Set (Duo Rows) :=
  duoSet fun w => {r | r.Box true w}

/-- Size bound on elastic pressure; we don't require any particular
precision relative to a model here. -/
def elasticBox (w : Width) : Set Ypk :=
  {e | Good w e ∧ WOver e tWeight univ (.const (Real.exp (-0.41)))}

/-- Radius for the update. -/
abbrev reach : 𝓡 := cpowN (-1e4)

variable [Reference]

def seedInput : Duo Input := fun _ => origin.input
def seedRows : Duo Rows := fun _ => origin.rows

def nearbyInput : Set (Duo Input) :=
  {i | i - seedInput ∈ reach • inputBox}

def nearbyRows : Set (Duo Rows) :=
  {r | r - seedRows ∈ reach • rowBox}

abbrev elasticReach : 𝓡 := cpowN (-1e3)

def elasticDomain : Set (Duo Rows) :=
  {r | r - seedRows ∈ elasticReach • rowBox}

/-- Row box, supported in wake. -/
def wakeBox : Set (Duo Rows) :=
  {x ∈ rowBox | ∀ w, (x w).Match front 0}

/-- Norm including normalized difference. -/
def rowSize (x : Duo Rows) : ℝ :=
  max ‖x .dry‖ ‖duoDiff x‖

open FullOp (step)
open ElasticOp (elastic)

section
variable [ElasticOp] [FullOp] [DirectMap]

def Matched (i : Duo Input) (r : Duo Rows) : Prop :=
  ∀ w, (r w).Match front (directSolve true (i w)).rows

/-- Regular elastic pressure update; on matched data respect localization. -/
class ElasticOpLaw : Prop where
  maps : MapsTo elastic elasticDomain (duoSet elasticBox)
  rig : RigOn elastic elasticDomain
  seed : ∀ w, elastic seedRows w = origin.elastic
  front {i r} (hi : i ∈ nearbyInput) (hr : r ∈ nearbyRows) (hm : Matched i r) (w) :
    Agree (Column HarmonicTransfer.front) (elastic r w) (directSolve true (i w)).elastic

/-- Regular row update, coarse bounds, preserves matching. -/
class WakeOpLaw : Prop where
  maps {i} (hi : i ∈ nearbyInput) {r} (hr : r ∈ nearbyRows) : rowSize (step i r) ≤ 1 ∧
    ∀ w b, (step i r w b).Good w.width
  rig : RigOn (Function.uncurry step) (nearbyInput ×ˢ nearbyRows)
  seed : step seedInput seedRows = seedRows
  front {i r} (hi : i ∈ nearbyInput) (hr : r ∈ nearbyRows) (hm : Matched i r) :
    Matched i (step i r)

/-- For the all-narrow problem we can use the direct solution even in
the wake, instead of the derivative-power estimate. -/
class DryOpLaw : Prop where
  step_direct {i} (hi : i ∈ nearbyInput) :
    let r : Duo Rows := fun w => (directSolve false (i w)).rows
    r ∈ nearbyRows → step i r = r

end

section
variable [Elastic] [ElasticOp]

/-- On pure inputs (the same data in both worlds), elastic pressure
agrees with the direct response. Also the narrow component always
agrees with the direct response. -/
class ElasticDryLaw : Prop where
  dry {r} (hr : r ∈ elasticDomain) :
    elastic r .dry = Elastic.response false (r .dry .spin).n
  pure {r} (hr : r ∈ elasticDomain) (h : r .dry = r .wet) :
    elastic r .dry = elastic r .wet

end

/-! ## Full solution -/

section
variable [ElasticOp] [FullOp] [DirectMap]

/-- Tolerance actually needed for the output. Our scale margins allow
rather crude losses in implicit-function bounds. -/
abbrev precision : 𝓡 := cpowN (-1e7)

/-- Full solution: close to seed, fixed point, agrees with masked on front. -/
structure Solved (s : Duo State) : Prop where
  input : (fun w => (s w).input) - seedInput ∈ precision • inputBox
  rows : (fun w => (s w).rows) - seedRows ∈ precision • rowBox
  elastic : (fun w => (s w).elastic) = ElasticOp.elastic (fun w => (s w).rows)
  fixed : FullOp.step (fun w => (s w).input) (fun w => (s w).rows) = (fun w => (s w).rows)
  masked : ∀ w, (s w).Match front (directSolve true (s w).input)

variable [Capacity] [Playbook]

class SolvedLaw : Prop where
  solved {s : Duo State} (hs : Full s) : Solved s

end

/-! ## Field bounds -/

/-- Field bounds relative to the nominal state. -/
structure Covered {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
    {a : Tile X} (f : State → Packet a) (s : Duo State) (cost err : ℝ) : Prop where
  fits : Packet.Fits (fun w => f (s w)) cost
  delta : Packet.Fits (fun w => f (s w) - f origin) err

variable [Vacuum]

/-- Estimates on derived fields. -/
structure Bounds (s : Duo State) (err : ℝ) : Prop where
  valid : ∀ w, ExteriorPotential.Valid (s w).iY
  diY : Covered State.diY s (Real.exp (-0.30)) err
  iF : Covered State.iF s (Real.exp (-0.30)) err
  bore : Covered State.bore s (Real.exp (-0.30)) err
  dip : Covered State.dip s (Real.exp (-0.30)) err
  dY : ∀ b, Covered (fun x => x.dY b) s (Real.exp (-0.30)) err
  p : ∀ b, Covered (fun x => x.p b) s (Real.exp (-0.30)) err
  elastic : Covered State.elastic s (Real.exp (-0.30)) err
  gr : Covered State.gr s 1 err

/-- Bounds useful when constructing the row update. -/
class FormLaw [ElasticOp] : Prop where
  bounds {i} (hi : i ∈ nearbyInput) {r} (hr : r ∈ nearbyRows) :
    Bounds (form i r) (Real.exp (-2e3))

/-- Bounds on final solution, with higher precision. -/
class FullBounds [Capacity] [Playbook] : Prop where
  bounds {s} (hs : Full s) : Bounds s (Real.exp (-1e6))

end ElasticDrive
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
