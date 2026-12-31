module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Local realization of the incoming datum

A germ statement in AP variables. At each point of the incoming face
from some specified starting time on, AP fields locally induce the metric
and realize the given `Beam`. Only the physical half-neighborhood and
the scri values are specified; thus different smooth continuations can be
used for the fields and the metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open AP AP.Scri

structure AtMinus (a : ℝ) (L : Tilt) (S : Beam) (g : V 4 → Mat 4 4) : Prop where
  live : Live L S (Ici a)
  germ (p : Pt) : p.u ≠ 0 → p.w = 0 → a ≤ p.v →
    Coord.IsMetricAt 2 g (event p) ∧
    ∃ s : Pt → State, IsEquiv s ∧ ∀ᶠ q in 𝓝 p, 0 ≤ q.w →
      ContDiffAt ℝ 2 s q ∧ FullAt 1 (lapse L) s q ∧
      g (event q) = gmat (lapse L q) (s q) q ∧
      (q.w = 0 → Encodes 1 L S (q.v, q.u) (s q))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
