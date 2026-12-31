module

public import OAI.Analysis.HeatKernel.LebesgueOperators
public import OAI.Analysis.VectorCalculus.OuterProductLp

/-!
# Kato solutions with critical initial data

For an initial velocity in `L³(ℝ³)`, the integral equation can be read at positive times
in `L⁶`. The condition `t^(1/4) ‖u(t)‖ → 0` specifies the behavior at the initial time.
Taking the supremum of the existence times defines the lifespan.

The local theory in [Estimates](Estimates.lean) constructs such a path and proves uniqueness.
[Persistence](Persistence.lean) identifies each positive-time restart with the bounded
mild evolution.
-/

@[expose] public noncomputable section

open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open Set Filter MeasureTheory
open scoped Topology OAI.Analysis.NormEstimates FastVector FastLp

namespace OAI.MathematicalPhysics.NavierStokes.Kato

scoped instance instFactOneLeThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
scoped instance instFactOneLeSix : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

/-- Mild solution on times (0,T], formulated in L⁶ with t^(1/4) vanishing condition.

At positive times, this also lives continuously in L∞, with the corresponding √t-weighted
norm vanishing at zero; it's continuous in L³ up to and including time 0. Thus we use the
same solution as in Paper IV "Openness in the critical velocity space". -/
structure Solves (ν : ℝ) (f : Leb 3 R3) (T : ℝ) (u : ℝ → Leb 6 R3) : Prop where
  cont : ContinuousOn u (Ioc 0 T)
  vanishes : Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ) * ‖u t‖) (𝓝[Ioc 0 T] 0) (𝓝 0)
  eqn : ∀ t ∈ Ioc 0 T,
    u t = heatLp 3 6 (ν * t) f +
      ∫ s in 0..t, -stokesLp 3 6 (ν * (t - s)) (outerProductLp volume 3 3 6 6 3 ℝ (u s) (u s))

def life (ν : ℝ) (f : Leb 3 R3) : EReal :=
  sSup {t | ∃ T : ℝ, t = T ∧ 0 ≤ T ∧ ∃ u, Solves ν f T u}

open Classical in
def sol (ν : ℝ) (f : Leb 3 R3) (t : ℝ) : Leb 6 R3 :=
  if h : ∃ u, Solves ν f t u then h.choose t else 0

/-- Pointwise velocity at positive times. -/
def vel (ν : ℝ) (f : Leb 3 R3) (t : ℝ) : R3 → R3 := contRep (sol ν f t)

end OAI.MathematicalPhysics.NavierStokes.Kato

end
