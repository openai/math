module

public import OAI.Geometry.PlaneColoring.ShortArc.Antipodes
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Metric calculations
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

variable {x y u v : ℂ} {r s : ℝ}

lemma dist_mid_lt (hu : dist u x ≤ r) (hv : dist v x ≤ r) (ne : u ≠ v) :
    dist (midpoint ℝ u v) x < r := by
  change midpoint ℝ u v ∈ Metric.ball x r
  rw [← interior_closedBall']
  exact (strictConvex_closedBall ℝ x r).openSegment_subset hu hv ne
    (midpoint_mem_openSegment ..)

lemma tangent_far (d : r + s ≤ dist x y)
    (ux : dist u x ≤ r) (uy : dist u y ≤ s)
    (vx : dist v x ≤ r) (ne : v ≠ u) :
    s < dist v y := by
  by_contra! vy
  exact d.not_gt ((dist_triangle x (midpoint ℝ v u) y).trans_lt
    (add_lt_add ((dist_comm _ _).trans_lt (dist_mid_lt vx ux ne)) (dist_mid_lt vy uy ne)))

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
