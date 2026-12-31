module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalCBG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# Criterion to identify the maximal globally hyperbolic development

See the manuscript's exhaustion argument (Ii3.3).

Assume a smooth vacuum development M which already contains
the past of a maximal development N. Suppose for a dense set of
observer launches in M, points with arbitrarily high curvature
(in the causal future of the surface) can send signals to the observer.
Then M is MG.

Indeed M embeds in N. For any such observer, its forward life interval in
N is no larger than in M. Otherwise all these peaks would embed
into a single compact causal diamond in N (between the surface and
an extra point on the observer), contradicting curvature blowup.
This coverage of launches suffices for maximality. Intuitively, missing
a point of N in the future implies missing an open set (its timelike
future), which some such observer must visit.

We use density of the signal launches, rather than needing tip exclusion
at a particular observer's first exit, as in the paper.
The criterion applies to both geometries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Set
open scoped ContDiff

theorem Lor.DevAt.initialSlice_of_le {N : Mfd 4} {g : Lor N} {U : Set N} {σ : V 3 → N}
    {k : ℕ∞ω} (h : g.DevAt k U σ) (hk : 2 ≤ k) : g.InitialSlice σ :=
  ⟨cdOn_univ.mp (h.cd.of_le hk), h.spacelike⟩

theorem Lor.DevAt.initialSlice {N : Mfd 4} {g : Lor N} {U : Set N} {σ : V 3 → N}
    (h : g.Dev U σ) : g.InitialSlice σ :=
  h.initialSlice_of_le (by decide)

namespace Cau

class MaximalAPI : Prop where
  mg {N : Mfd 4} {g : Lor N} {U : Set N} {σ : V 3 → N} :
    g.Dev U σ → g.PastMax U σ →
    Dense {l | ∀ B : ℝ, ∃ t ≥ 0, g.Lives U (g.launch σ l) t ∧
      ∃ x ∈ g.future U (range σ),
        g.Causal U x (g.pos U (g.launch σ l) t) ∧ B < |g.kretsch x|} →
    g.MG U σ

end Cau

namespace Lor.DevAt
export Cau.MaximalAPI (mg)
end Lor.DevAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
