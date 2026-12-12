import OAI.Geometry.Skein.Khovanov.LeeDeformation
import OAI.Geometry.Skein.Lee.ClosedRealization
import OAI.Geometry.Skein.Lee.TensorHomology
import OAI.Geometry.Skein.Projection.ClosedMovieMap
import OAI.Geometry.Skein.Projection.RegularTile

/-!
A change of coordinates fixed outside an open time interval preserves the corresponding closed slab.
-/

namespace OAI.Geometry.Skein.Projection.RectangleMap

noncomputable section

open Set Filter Function _root_.Topology
open scoped ContDiff _root_.Topology Matrix Classical
open Lee.BasedTangle Lee.Diagram
open Lee.Complexes Lee.Complexes.ChainComplex
open Lee.Khovanov Lee.Khovanov.ClosedTangles
open OAI.Topology.AlexanderSpanier

variable {W : FramedSurface} {a b l r : ℝ} {p i : ClosedMap}

variable {k : SpaceTime→SpaceTime}

theorem preserves_time_interval
  (t : SmoothInvertible k) (v : EqOn k id {x : SpaceTime | x.1 ∉ Ioo a b}) (x : SpaceTime) :
    x.1 ∈ Icc a b ↔ (k x).1 ∈ Icc a b := by
   by_cases m : k x = x
   · rw [m]
   exact iff_of_true (by_contra fun y => m (v (fun z => y (Ioo_subset_Icc_self z))))
       (by_contra fun y => m (t.bijective.1 (v (fun z => y (Ioo_subset_Icc_self z)))))

theorem slab_pullback
  (t : SmoothInvertible k) (v : EqOn k id {x : SpaceTime | x.1 ∉ Ioo a b}) :
    (W.pullback k).slab a b = k ⁻¹' W.slab a b := by
 ext w
 exact and_congr (preserves_time_interval t v w) Iff.rfl

end

end OAI.Geometry.Skein.Projection.RectangleMap
