module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt

/-!
# Metric regularity and local representative notation
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology
set_option autoImplicit false

variable {d : ℕ} {P : Type}

/-- An ambient representative near `x` (typically on a coordinate set). -/
structure RepAt {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ∞) (f : E → F) (s : Set E) (x : E) (F' : E → F) : Prop where
  eq : F' =ᶠ[𝓝[s] x] f
  reg : CAt k F' x

/-- A local metric representative near a coordinate point. -/
structure Chart.RepMetricAt (c : Chart d P) (k : ℕ∞) (g : P → Mat d)
    (x : X d) (G : X d → Mat d) : Prop where
  eq : G =ᶠ[𝓝[c.box] x] c.metric g
  metricAt : MetricAt k G x

namespace Atlas
variable (M N : Atlas d)

/-- Pseudo-Riemannian metric. -/
structure GoodMetric (k : ℕ∞) (g : M → Mat d) : Prop where
  good : M.Good (k+1)
  metric : M.Metric k g
  isMetric : ∀ p ∈ M.pts, (g p).IsMetric

/-- Local pseudo-Riemannian isometry at a point of the source.
Does not require local surjectivity (for use at boundary points). -/
structure MetricIsoAt (g : M → Mat d) (h : N → Mat d)
    (f : M → N) (p : M) : Prop where
  map : M.MapAt N 2 f p
  metric : M.pull N f h =ᶠ[𝓝[M.pts] p] g

end Atlas

namespace ST
variable (S : ST)

/-- Raw chart components as a coordinate spacetime. -/
abbrev inChart (c : Chart 4 S) : ST :=
  coord c.box (c.metric S.g) (c.cov S.τ)

abbrev SpacelikeAt (M : Atlas d) (f : M → S) (p : M) : Prop :=
  (M.pull S.toAtlas f S.g p).PosDef

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
