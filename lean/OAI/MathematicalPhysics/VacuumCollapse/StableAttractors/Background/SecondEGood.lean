module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRChain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup

/-!
# Background predicate (V E3; Stock)

The stability conditions are phrased using pointwise decay of classical
chains of matching solution blocks. Under our size hypotheses
(`EReady`), this is equivalent to the spectral definition at level
one as in E3. See `Second.E.WaveAPI`, `Compiled.stable_iff`: an
application of the period principle with transport decay at levels
one and ten.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background

set_option autoImplicit false

open Cyl ER

/-- Data admitted in the background class throughout Stock.
The enhanced conditions are separate. -/
structure Good (b : Background) (c : Source.Config) : Prop where
  geometry : b.Geometry c
  setup : Setup b.L b.H b.par
  reg : b.RegPar (4*c.M)
  solved : b.Solved
  time : ∀ s, ∀ x ∈ tube 1, Timelike (b.G s x) dtCov ((b.par s).T x)
  damp : ∀ s, ∃ n : X 4 → Norms, COn ⊤ n (tube 1) ∧ Periodic n b.L ∧
    ∀ x ∈ tube 1, ((b.law s).freeze (b.g s)).Damped (b.g s) n x
  inner : Wave.Dies ((b.law .inner).cF (b.g .inner)) 30 .out (ball 1) 0 b.L
  outer : Wave.Dies ((b.law .outer).linF (b.g .outer)) 30 .supp (ball 1) 0 b.L

/-- Additional hypotheses in the enhanced stage; used in conjunction
with `Good`. -/
structure Enhanced (b : Background) : Prop where
  central : b.Central
  gauge : Wave.Dies ((b.law .inner).xF (b.g .inner)) 30 .out (ball 1) 0 b.L

/-- Local coefficients at the background, feedbacks frozen. -/
abbrev frozen (b : Background) (s : Side) : Frozen :=
  (b.law s).freeze (b.g s)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background
