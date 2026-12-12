import OAI.Geometry.ExoticSphere.VertexCharge.PeripheralClasses
import OAI.Geometry.Skein.SewingOperations

/-!
Connectedness of the vertex interiors supplies the collar hypotheses used for phase transport.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Skein.EnhancedSewing Decomposition Incidence Manifold.Gluing
open Set Function

lemma pageConnected (n : ℕ) : ConnectedSpace (Pages.PlanarCurves.page n).X :=
  isConnected_iff_connectedSpace.mp
    ((Pages.PlanarCurves.finite_punctures n).countable.isConnected_compl_of_one_lt_rank (by simp))

lemma diskConnected : ConnectedSpace orientedOpenDisk.X := by
  change ConnectedSpace ↥{z : ℂ | ‖z‖ < 1}
  rw [show {z : ℂ | ‖z‖ < 1} = Metric.ball (0:ℂ) 1 by ext; simp]
  apply isConnected_iff_connectedSpace.mp
  exact (convex_ball ..).isConnected ⟨0, Metric.mem_ball_self (by norm_num)⟩

lemma VertexModel.connected {Y : Manifold.Collars.OrientedManifold 3} {b : Bool}
    (T : VertexModel Y b) :
    PreconnectedSpace Y.X := by
  refine ⟨?_⟩
  have := pageConnected 2
  have := diskConnected
  have : ConnectedSpace pantsBundle.X :=
    inferInstanceAs (ConnectedSpace (Circle × (Pages.PlanarCurves.page 2).X))
  have : ConnectedSpace diskBundle.X :=
    inferInstanceAs (ConnectedSpace (Circle × orientedOpenDisk.X))
  cases h : b
  · rw [← range_eq_univ.mpr (T.prod_surj h)]
    exact isPreconnected_range T.base.embedding.continuous
  · rw [← T.cover' (range T.base.f ∪ range (T.tube h).f)
        (fun _ => .inl ⟨_, rfl⟩) (fun _ _ => .inr ⟨_, rfl⟩)]
    let z : orientedOpenDisk.X := ⟨1/2, by change ‖(1 : ℂ)/2‖ < 1; norm_num⟩
    exact (isPreconnected_range T.base.embedding.continuous).union ((T.tube h).f (1, z))
      ((T.wet h (1, z)).mpr ((disk_zero z).not.mp (by change 1/2 ≠ (0 : ℂ); norm_num)))
      ⟨_, rfl⟩ (isPreconnected_range (T.tube h).embedding.continuous)

lemma vent_of_inside (M : Manifold.Collars.CollaredPiece 2) [PreconnectedSpace M.inside.X]
    (y : M.bd.X) :
    NoCompactInteriorComponent M := by
  apply NoCompactInteriorComponent.of_meets_boundary
  intro x
  refine ⟨y, ?_⟩
  let a := fun t => M.body.collar.map (y, t)
  have e : IsPreconnected (range M.interiorInclusion ∪ range a) := by
    have p := isPreconnected_range M.body.inner.open_emb.continuous
    have q := isPreconnected_range
      (M.body.collar.emb.continuous.comp (continuous_const (y := y) |>.prodMk continuous_id))
    let t : OpenUnit := ⟨1/2, by constructor <;> norm_num⟩
    exact p.union _ ⟨_, M.body.map_innerCollar (y, t)⟩ ⟨_, rfl⟩ q
  exact e.subset_connectedComponent (.inl ⟨_, rfl⟩) (.inr ⟨_, rfl⟩)

def SeamModel.distinguishedBoundary {r : HeightSplitting} {P : SeamDecomposition r} {i}
    (T : SeamModel P i) :
    IncidentSlots i :=
  T.freeBoundaries.symm ⟨some 0, by simp⟩

lemma SeamModel.vent {r : HeightSplitting} {P : SeamDecomposition r} {i} (T : SeamModel P i) :
    NoCompactInteriorComponent (piece P i) := by
  have := T.toVertexModel.connected
  exact vent_of_inside _ ((P.seamBoundary i).chart T.distinguishedBoundary (1, 1))

end VertexCharge

end

end OAI.Geometry.ExoticSphere
