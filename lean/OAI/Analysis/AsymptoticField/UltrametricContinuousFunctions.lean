module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! Ultrametric instance for bounded continuous maps. -/

namespace OAI.Analysis.AsymptoticField

public section

open BoundedContinuousFunction

instance {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    [IsUltrametricDist Y] : IsUltrametricDist (X →ᵇ Y) where
  dist_triangle_max f g h :=
    (BoundedContinuousFunction.dist_le (dist_nonneg.trans (le_max_left ..))).mpr fun x =>
      (IsUltrametricDist.dist_triangle_max (f x) (g x) (h x)).trans
        (max_le_max (dist_coe_le_dist x) (dist_coe_le_dist x))

end

end OAI.Analysis.AsymptoticField
