module

public import OAI.Analysis.AsymptoticField.VectorRepresentation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Clock
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition
public import OAI.Analysis.Calculus.JetBounds.Definition

/-!
# Eulerian fields of the moving cage (Paper III §RW)

Ambient and vorticity in the placement used by the nominal solver.
In chamber slot variables; Col ambient is extended to the whole
space, vorticity **not** periodized. The two levels:

* Field of scales (Col): `Cloud.H`, `Basin.ω`.
* Real representatives (Raw): `Cloud.sky`, `Castle.ω`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Cage

open Analysis.AsymptoticField Set

/-- Nominal Eulerian ambient through the main chamber.
* `H`: Col velocity, whole-space extension.
* `sky`: raw representative in the main sealed region
  (can be periodic).
-/
class Cloud [Scale] where
  H : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  sky : RepresentativeSequence (ℝ → R3 → R3)

/-- Eulerian vorticity through the handoff and later, at the Col level.
Supplied at K deployment. -/
class Basin [Scale] where
  ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Raw castle vorticity, frozen at the endpoints outside the play.
Supplied at the wall weave. -/
class Castle where
  ω : RepresentativeSequence (ℝ → R3 → R3)

/-- Unperiodized self velocity at the Col level. -/
def Basin.wind [Scale] [Basin] (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  NearlyInternal.cBs (Basin.ω t)

/-- Unperiodized self velocity at the raw level. -/
def Castle.wind [Castle] (i : ℕ) (t : ℝ) : R3 → R3 :=
  biotSavart 0 (Castle.ω i t)

/-- Solve interval at a given raw index. -/
abbrev play [Scale] [ChamberPackets.ReelClock] (i : ℕ) :=
  Icc (ChamberPackets.ReelClock.a i) (ChamberPackets.ReelClock.b i)

/-!
## Castle bills

Uses the real-coordinate representative of the chamber seal (`D`).
-/

open ChamberPackets IV PhysicalCascade
open scoped ContDiff FastVector

variable [Scale] [Params] [ReelClock]

namespace Castle

variable [Castle]

/-- Exterior input for operation in slot coordinates, at one raw scale. -/
structure Bill [Almanac] (i : ℕ) : Prop where
  smooth (t) : ContDiff ℝ ∞ (Castle.ω i t)
  closed (t) : coordDivergence (Castle.ω i t) = 0
  support (t) : Function.support (Castle.ω i t) ⊆ Metric.closedBall 0 (cash 420 i)
  secure {t x} : t ∈ play i → Castle.ω i t x ≠ 0 → 0.98 ≤ D i t x
  small (t x) : ‖Castle.ω i t x‖ ≤ big 700 i ^ (1.10 : ℝ)
  jet (t) : JetBoundOn 800 1 1 (Castle.ω i t) univ (big 880 i)
  smooth_wind (t) : ContDiff ℝ ∞ (wind i t)
  bound (t) {x} : ‖x‖ ≤ big 285 i → ‖wind i t x‖ ≤ big 300 i
  jet_wind (t) : JetBoundOn 700 1 1 (wind i t) univ (big 881 i)

end Castle

/-- Smooth representative in space, using Cartesian raw coordinates. -/
abbrev Sprouts (F : RepresentativeSequence (R3 → R3))
    (f : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  SMRep (fun i x => (F i (WithLp.toLp 2 x)).ofLp) f

/-- Real estimates and match to Col. -/
class Fortified [Castle] [Basin] [Almanac] : Prop where
  bill : Ev i, Castle.Bill i
  vorticity {T : RepresentativeSequence ℝ} {t : 𝓡} : Represents T t → (Ev i, T i ∈ play i) →
    Sprouts (fun i => Castle.ω i (T i)) (Basin.ω t)
  wind {T : RepresentativeSequence ℝ} {t : 𝓡} : Represents T t → (Ev i, T i ∈ play i) →
    Sprouts (fun i => Castle.wind i (T i)) (Basin.wind t)

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes
