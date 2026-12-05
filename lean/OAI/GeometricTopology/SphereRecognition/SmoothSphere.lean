module

public import OAI.Yamabe.FourSphere
public import OAI.AlgebraicTopology.SphereEngulfing.ChartBoundary
public import OAI.DifferentialTopology.Handles.ColumnOperations
public import OAI.DifferentialTopology.Handles.WhitneyDisk.Reduction
public import OAI.DifferentialTopology.Handles.SimplyConnectedExterior
public import OAI.DifferentialTopology.Handles.CommonExterior.Existence
public import OAI.DifferentialTopology.ManifoldRetracts
public import OAI.DifferentialTopology.Handles.DoubledSublevels
public import OAI.DifferentialTopology.Handles.IndexDecomposition
public import OAI.AlgebraicTopology.LocalHomology.Orientation
public import OAI.AlgebraicTopology.HomotopySphere.Recognition

namespace OAI

@[expose] public section

/-!
# Recognition of smooth homotopy four-spheres

We use the topological recognition theorem with the given smooth atlas.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff
open GeometricTopology.SmoothEmbedding DifferentialTopology DifferentialTopology.Handles
open scoped Levels

set_option autoImplicit false
set_option synthInstance.maxSize 8192

namespace GeometricTopology.SphereRecognition

theorem recognize_doubled_level : SphereRecognition :=
  sphere_recognition_of_handle_moves handle_slide_principle finger_move_principle (WhitneyDisk.whitney_move_of_tower_filling CommonExterior.fill_tower_disk)

variable {X : Type} [TopologicalSpace X] [ChartedSpace Yamabe.Coord4 X]

open OpenPartialHomeomorph in
theorem euclidean_chart (x : X) :
    ∃ e : Yamabe.Coord4 → X, IsOpenEmbedding e ∧ e 0 = x := by
  let e := chartAt Yamabe.Coord4 x
  have hx : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr, v⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let F := univBall (e x) r
  let f := F.trans e.symm
  have t : f.source = univ := by
    apply eq_univ_of_forall
    intro p
    change p ∈ F.source ∧ F p ∈ e.target
    have hp : p ∈ F.source := by simp [F]
    exact ⟨hp, v ((univBall_target (e x) hr) ▸ F.mapsTo hp)⟩
  have w := f.isOpenEmbedding t
  refine ⟨f, w, ?_⟩
  change e.symm (univBall (e x) r 0) = x
  rw [univBall_apply_zero, e.left_inv hx]

theorem hasEuclideanAtlas : AlgebraicTopology.LocalHomology.HasEuclideanAtlas X 4 := by
  intro x
  obtain ⟨e, he, hx⟩ := euclidean_chart x
  let u := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toHomeomorph
  have h := he.comp u.isOpenEmbedding
  refine ⟨⟨⟨e ∘ u, h.continuous⟩, h⟩, u.symm 0, ?_⟩
  exact (congrArg e (u.apply_symm_apply 0)).trans hx

variable [IsManifold (𝓡 4) ∞ X] [CompactSpace X] [T2Space X]

/-- It suffices to fill spheres of dimension zero, one and two in X. -/
theorem homeomorphic_of_disk_extensions [Nonempty X] (w : TwoConnected X) :
    Nonempty (X ≃ₜ Yamabe.Sphere4) := by
  obtain ⟨g, hg, _⟩ := exists_retract_of_manifold (𝓡 4) (X := X)
  have ht : HasDimension X 4 := by simpa using hg
  have p := w.1.isPathConnected.isConnected.isPreconnected
  have : PreconnectedSpace X := preconnectedSpace_iff_univ.mpr p
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact Yamabe.Coord4 X
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e, he, _⟩ := euclidean_chart x
  have : Nontrivial X := he.injective.nontrivial
  let W := e '' sphere 0 1
  have hc : IsClosed W := ((isCompact_sphere (0 : euclidean 4) 1).image he.continuous).isClosed
  have hn : e 0 ∈ Wᶜ := by
    change e 0 ∉ e '' sphere 0 1
    rw [he.injective.mem_set_image]
    simp
  obtain ⟨f, a, b, c, l, q, r⟩ := exists_punctured_sublevel ht p (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨a', i, j, k, m, z⟩ := l.liftedTrace w
  have := m.upperLevel_nonempty
  apply (AlgebraicTopology.SphereEngulfing.sphere_iff_sphere_chart he 1 zero_lt_one).mpr
  exact m.wall q (disjoint_compl_right.mono_right r) (recognize_doubled_level z)

theorem homeomorphic_of_homotopy
    (u : Nonempty (ContinuousMap.HomotopyEquiv X Yamabe.Sphere4)) :
    Nonempty (X ≃ₜ Yamabe.Sphere4) := by
  obtain ⟨v⟩ := u
  change ContinuousMap.HomotopyEquiv X (unitEuclideanSphere 5) at v
  have : Nonempty X := (unitEuclideanSphere_ne (by decide)).map v.symm
  exact homeomorphic_of_disk_extensions
    ⟨SphereExtensionProperty.of_homotopyEquiv _ v (fill_euclideanSphere (by decide)), SphereExtensionProperty.of_homotopyEquiv _ v (fill_euclideanSphere (by decide)),
      SphereExtensionProperty.of_homotopyEquiv _ v (fill_euclideanSphere (by decide))⟩

open AlgebraicTopology AlgebraicTopology.SingularChains in
omit [IsManifold (𝓡 4) ∞ X] in
theorem homotopy_of_H2 [SimplyConnectedSpace X] (h₂ : Subsingleton (Homology ℤ X 2)) :
    Nonempty (ContinuousMap.HomotopyEquiv X Yamabe.Sphere4) := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact Yamabe.Coord4 X
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace Yamabe.Coord4 X
  have atlas : AlgebraicTopology.LocalHomology.HasEuclideanAtlas X (3 + 1) := hasEuclideanAtlas
  apply AlgebraicTopology.HomotopySphere.BallChart.homotopy_sphere_of_homology atlas
  intro i hi
  rcases i with _|_|_|_|i
  · exact Paths.vanishes_first ℤ
  · exact h₂
  · exact AlgebraicTopology.LocalHomology.Orientation.vanishes_below_top ℤ atlas
  · exact (hi rfl).elim
  · exact AlgebraicTopology.LocalHomology.Orientation.vanishes_above_dimension ℤ atlas _ (by omega)

/-- Integral singular homology in degree two is the only additional
homology input needed on a closed simply connected smooth four-manifold. -/
theorem homeomorphic_of_H2 [SimplyConnectedSpace X]
    (h₂ : Subsingleton (AlgebraicTopology.SingularChains.Homology ℤ X 2)) :
    Nonempty (X ≃ₜ Yamabe.Sphere4) :=
  homeomorphic_of_homotopy (homotopy_of_H2 h₂)

end GeometricTopology.SphereRecognition

end

end OAI
