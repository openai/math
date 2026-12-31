module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Scales for schedule estimates [V] F2

Two parallel hypotheses for support geometry. Roughly: period bounded
below and comoving range bounded and away from axis (StageScale) or
origin (StageLevel), allowing gauge factors. The latter weaker condition
is useful for imposing moments remotely.

See `StageBounds`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl Wedge

/-- Range of rates in which estimates are uniform. -/
structure Calibrated (G : Gauge) (c : Config) (v : ℋ Rates) : Prop where
  good : Ev (Good c v)
  limited : G.Dom v 1
  speed : ordinary.Dom (1 : ℋ ℝ) v.κ

/-- Gauge-controlled support box and timing. -/
structure StageScale (G : Gauge) (c : Config) (v : ℋ Rates) (L : ℋ ℝ)
    (B : ℋ (Set (X 3))) : Prop extends Calibrated G c v where
  pos : Ev (0 < L)
  step : G.Dom (1 : ℋ ℝ) L
  tight : Ev (Tight B)
  limited_box (y : ℋ (X 3)) (hy : Ev (y ∈ B)) : G.Dom y 1
  off (y : ℋ (X 3)) (hy : Ev (y ∈ B)) : G.Dom (1 : ℋ ℝ) ‖X.tail y‖

/-- As StageScale, but only require quantitative separation from the origin. -/
structure StageLevel (G : Gauge) (c : Config) (v : ℋ Rates) (L : ℋ ℝ)
    (B : ℋ (Set (X 3))) : Prop extends Calibrated G c v where
  pos : Ev (0 < L)
  step : G.Dom (1 : ℋ ℝ) L
  tight : Ev (Tight B)
  limited_box (y : ℋ (X 3)) (hy : Ev (y ∈ B)) : G.Dom y 1
  off (y : ℋ (X 3)) (hy : Ev (y ∈ B)) : G.Dom (1 : ℋ ℝ) ‖y‖

/-- Homogeneous radius, on all three coordinates. -/
def boxRadius (v : Rates) (x : X 3) : ℝ := max |x 0| (rho v (X.tail x))

/-- Aligned spacetime derivative costs for pulses. -/
def pulseCost (v : Rates) (d R : ℝ) : X 4 :=
  X.cons R (fun i => R * d ^ (-wt v i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
