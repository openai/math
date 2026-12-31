module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePilot

/-!
# Calibration to the ruling and fan

The seed may have been carefully designed (`Sharp`); we want tight
bounds even rebuilding the tube over a different host. The `sharp`
parameters below switch these bounds on. This includes an estimate
of the u-field near the waist, not just the velocities along rulings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Kit Cyl
open Set
variable [Epoch]

/-- A cylinder-time velocity in the bend fan. -/
def fanVel [Cur] (l : Kit.Lens) (θ : ℝ) :=
  Ray.event 1 (Ray.rhs stationI 0 l.t (Cast.fan l θ).z)

/-- Agreement with a fan velocity up to positive lapse, to shutter precision. -/
def InFan (l : ℋ Kit.Lens) (v : ℋ (X 4)) : Prop :=
  Ev (0 < v 0) ∧ ordinary.Dom (1 : ℋ ℝ) (v 0) ∧
    ∃ θ : ℋ ℝ, Ev (θ ∈ Icc 0 1) ∧ K.g.Dom (v - v 0 • fanVel l θ) shutter

/-- Station-based criterion for sharp calibration, checked by the planner. -/
structure Sharp (l : ℋ Kit.Lens) (σ : ℋ Seed) : Prop where
  key (u : ℋ ℝ) (hu : Ev (|u| ≤ 8 * shutter)) :
    K.g.Dom (σ.label u - (rail l).key) shutter
  waist (u : ℋ ℝ) (hu : Ev (|u| ≤ 8 * shutter)) :
    InFan l (deriv (fun z => ((rail l).orbit nomLoom σ z 0).1) u)

/-- Tube embedding read on the cylinder, absolute timestamps. -/
def traceEmb [Cur] (l : Kit.Lens) (b : Tube) (s : Side) :=
  fun x => readCylinder s (b.emb x + (album l).offset)

def ruleVel [Cur] (l : Kit.Lens) (s : Side) (t : ℝ) :=
  Ray.event 1 (Ray.rhs (station.wide s) 0 t (l.line s t))

/-- Position and t-field compared to nominal ruling in a cylinder chart.
Power-small errors; shutter-sized if sharp. -/
structure TraceAt (l : ℋ Kit.Lens) (b : ℋ Tube)
    (x : ℋ (X 4)) (s : Side) (t : ℋ ℝ) (sharp : Prop) : Prop where
  speed :
    let v : ℋ (X 4) := pd 3 (traceEmb l b s) x
    ordinary.Dom v 1 ∧ Ev (0 < v 0) ∧ ordinary.Dom (1 : ℋ ℝ) (v 0)
  near :
    let v : ℋ (X 4) := pd 3 (traceEmb l b s) x
    Fleck (traceEmb l b s x) (Ray.event t (l.line s t)) ∧
    Fleck v (v 0 • ruleVel l s t)
  track (h : sharp) :
    let v : ℋ (X 4) := pd 3 (traceEmb l b s) x
    K.g.Dom (traceEmb l b s x - Ray.event t (l.line s t)) shutter ∧
    K.g.Dom (v - v 0 • ruleVel l s t) shutter

structure Calibrated (l : ℋ Kit.Lens) (A : ℋ Rail) (b : ℋ Tube) (sharp : Prop) : Prop where
  trace {x : ℋ (X 4)} (hx : On A x) (hw : ¬ Frost A (x 3)) (s : Side) (t : ℋ ℝ)
      (ht : Ev (t ∈ l.lineTimes s ∧ stamp l s t = x 3)) :
    TraceAt l b x s t sharp
  waist {x : ℋ (X 4)} (hx : On A x) (ht : Ev (|x 3| ≤ shutter ^ 20)) (h : sharp) :
    InFan l (pd 0 b.emb x) ∧ TraceAt l b x .inner l.t True

/-- Unified input protocol for uncut and extended builds. -/
structure Reed.Builds {n} (D : Reed n) (l : ℋ Kit.Lens) (A : ℋ Rail)
    (σ : ℋ (X n → Seed)) : Prop where
  ok : Ev l.Ok
  loom : ((@A = (rail l : ℋ Rail)) ∧ D.Inner A) ∨
    ((@A = (xRail l : ℋ Rail)) ∧ D.Outer A)
  loaded : D.Loaded A σ

structure Calibration : Prop where
  schedule : Scheduled
  built {n} {D : Reed n} {l : ℋ Kit.Lens} {A : ℋ Rail} {σ : ℋ (X n → Seed)} (h : D.Builds l A σ) :
    Calibrated l A (D.draw A σ D.p) (Sharp l (σ D.p))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
