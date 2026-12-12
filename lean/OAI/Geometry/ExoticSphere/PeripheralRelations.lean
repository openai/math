import OAI.Geometry.ExoticSphere.PunctureHolonomy

/-!
Compute the peripheral holonomy at the eight attaching regions. Transport from the western piece
identifies the two slopes paired at each torus cylinder.
-/

namespace OAI.Geometry.ExoticSphere.PeripheralRelations

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth CableGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient SeamRelations BarHolonomy.MatchRelations BarHolonomy
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open PunctureHolonomy.CircleProduct hiding fiber
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192

variable {G : Type*} [Group G] (T : Transport Unfilled.FilledSpace G)

abbrev holonomy (f : AttachingRegions.Port) := peripheral T AttachingRegions.body charts f 1

abbrev cableTransport6 := (T.pull MatchRelations.seam6).pull Cable.includeProduct6

abbrev cableTransport7 := (T.pull MatchRelations.seam7).pull Cable.includeProduct7

abbrev peripheral0 := peripheral (T.pull seam0) FourthHoleFilling.filledBody (shearCharts height0)

abbrev peripheral1 := peripheral (T.pull seam1) FaceDecomposition.baseProduct (shearCharts height1)

abbrev peripheral2 := peripheral (T.pull seam2) FaceDecomposition.baseProduct (shearCharts height2)

abbrev peripheral3 := peripheral (T.pull seam3) region3 (shearCharts height3)

abbrev peripheral4 := peripheral (T.pull seam4) region4 (shearCharts height4)

abbrev peripheral5 := peripheral (T.pull seam5) region5 (shearCharts height5)

abbrev peripheral6 := peripheral (cableTransport6 T) product6 (shearCharts height6)

abbrev peripheral7 := peripheral (cableTransport7 T) product7 (shearCharts height7)

lemma cable_embedding6 (i : Fin 2) (x : Manifold.TorusModel.Torus) :
    TorusHolonomy.boundaryInclusion region6 freeCharts i x = Cable.includeProduct6
      (TorusHolonomy.boundaryInclusion product6 (shearCharts height6) (freeIndex6 i) x) := by
  exact (quotient6.map_free_boundary _).trans (congrArg project6 (congrArg source6.collar.boundary
        (realizes_seam6.free.map_chart i x)))

lemma cable_embedding7 (i : Fin 2) (x : Manifold.TorusModel.Torus) :
    TorusHolonomy.boundaryInclusion region7 freeCharts i x = Cable.includeProduct7
      (TorusHolonomy.boundaryInclusion product7 (shearCharts height7) (freeIndex7 i) x) := by
  exact (quotient7.map_free_boundary _).trans (congrArg project7 (congrArg source7.collar.boundary
        (realizes_seam7.free.map_chart i x)))

private lemma embedding0_eq (j : Fin 3) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port0 j) =
      seam0.comp (TorusHolonomy.boundaryInclusion FourthHoleFilling.filledBody
        (shearCharts height0) j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port0 (j : Fin 3) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port0 j) v = peripheral0 T j 1 v := by
  unfold PeripheralRelations.holonomy peripheral0 peripheral; rw [embedding0_eq]
  repeat rw [← T.pull_comp]

private lemma embedding1_eq (j : Fin 3) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port1 j) =
      seam1.comp (TorusHolonomy.boundaryInclusion FaceDecomposition.baseProduct
        (shearCharts height1) j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port1 (j : Fin 3) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port1 j) v = peripheral1 T j 1 v := by
  unfold PeripheralRelations.holonomy peripheral1 peripheral; rw [embedding1_eq]
  repeat rw [← T.pull_comp]

private lemma embedding2_eq (j : Fin 3) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port2 j) =
      seam2.comp (TorusHolonomy.boundaryInclusion FaceDecomposition.baseProduct
        (shearCharts height2) j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port2 (j : Fin 3) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port2 j) v = peripheral2 T j 1 v := by
  unfold PeripheralRelations.holonomy peripheral2 peripheral; rw [embedding2_eq]
  repeat rw [← T.pull_comp]

private lemma embedding3_eq (j : Fin 3) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port3 j) =
      seam3.comp (TorusHolonomy.boundaryInclusion region3 (shearCharts height3) j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port3 (j : Fin 3) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port3 j) v = peripheral3 T j 1 v := by
  unfold PeripheralRelations.holonomy peripheral3 peripheral; rw [embedding3_eq]
  repeat rw [← T.pull_comp]

private lemma embedding4_eq (j : Fin 3) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port4 j) =
      seam4.comp (TorusHolonomy.boundaryInclusion region4 (shearCharts height4) j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port4 (j : Fin 3) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port4 j) v = peripheral4 T j 1 v := by
  unfold PeripheralRelations.holonomy peripheral4 peripheral; rw [embedding4_eq]
  repeat rw [← T.pull_comp]

private lemma embedding5_eq (j : Fin 3) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port5 j) =
      seam5.comp (TorusHolonomy.boundaryInclusion region5 (shearCharts height5) j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port5 (j : Fin 3) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port5 j) v = peripheral5 T j 1 v := by
  unfold PeripheralRelations.holonomy peripheral5 peripheral; rw [embedding5_eq]
  repeat rw [← T.pull_comp]

private lemma embedding6_eq (j : Fin 2) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port6 j) =
      MatchRelations.seam6.comp (TorusHolonomy.boundaryInclusion region6 freeCharts j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port6 (j : Fin 2) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port6 j) v = peripheral6 T (freeIndex6 j) 1 v := by
  unfold PeripheralRelations.holonomy peripheral6 peripheral; rw [embedding6_eq]
  rw [show TorusHolonomy.boundaryInclusion region6 freeCharts j = Cable.includeProduct6.comp
      (TorusHolonomy.boundaryInclusion product6 (shearCharts height6)
        (freeIndex6 j)) from ContinuousMap.ext (cable_embedding6 j)]
  repeat rw [← T.pull_comp]
  rfl

private lemma embedding7_eq (j : Fin 2) :
    TorusHolonomy.boundaryInclusion AttachingRegions.body charts (port7 j) =
      MatchRelations.seam7.comp (TorusHolonomy.boundaryInclusion region7 freeCharts j) :=
  ContinuousMap.ext (fun _ => rfl)

@[simp] lemma holonomy_port7 (j : Fin 2) (v : BarHolonomy.Slope) :
    PeripheralRelations.holonomy T (port7 j) v = peripheral7 T (freeIndex7 j) 1 v := by
  unfold PeripheralRelations.holonomy peripheral7 peripheral; rw [embedding7_eq]
  rw [show TorusHolonomy.boundaryInclusion region7 freeCharts j = Cable.includeProduct7.comp
      (TorusHolonomy.boundaryInclusion product7 (shearCharts height7)
        (freeIndex7 j)) from ContinuousMap.ext (cable_embedding7 j)]
  repeat rw [← T.pull_comp]
  rfl

variable {Y M Y' : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing vertical.collar horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] (P : Surgery.HandleAttachment D M Y')

lemma equal_after_gluing (i : Slot) (x : Manifold.TorusModel.Torus) :
    westInclusion P (TorusHolonomy.boundaryInclusion AttachingRegions.body charts
        (source.index i) x) = westInclusion P (TorusHolonomy.boundaryInclusion AttachingRegions.body
        charts (target.index i) ((target.matrix i).act x)) := by
  let s := AttachingRegions.BoundaryGluing.quotient P; apply congrArg P.body.collar.boundary
  have k : charts.chart (source.index i) x = AttachingRegions.gluing.left (slotCharts.chart i x) :=
    ((realizes_gluing.src.map_chart i x).trans (congrArg (charts.chart (source.index i))
          (TorusMatrix.one_act x))).symm
  have l :
      AttachingRegions.gluing.right (slotCharts.chart i x) = charts.chart (target.index i)
        ((target.matrix i).act x) :=
    realizes_gluing.dest.map_chart i x
  change AttachingRegions.BoundaryGluing.projection P (AttachingRegions.body.collar.boundary
      (charts.chart _ _)) = AttachingRegions.BoundaryGluing.projection P
    (AttachingRegions.body.collar.boundary (charts.chart _ _))
  rw [k, ←l]; exact (s.model.identifies _)

lemma holonomy_compatible (T : Transport M G) (i : Slot) (w : BarHolonomy.Slope) :
    PeripheralRelations.holonomy (T.pull (westInclusion P)) (source.index i) w =
    PeripheralRelations.holonomy (T.pull (westInclusion P)) (target.index i)
      (transform (target.matrix i) w) := by
  unfold PeripheralRelations.holonomy peripheral; conv_rhs =>
    arg 2; rw [show (1 : Manifold.TorusModel.Torus) = (target.matrix i).act 1 by simp [TorusMatrix.act]; rfl]
  rw [← holonomy_transform, pull_comp, pull_comp, pull_comp]
  apply holonomy_congr; apply T.pull_congr; exact equal_after_gluing P i

end

end OAI.Geometry.ExoticSphere.PeripheralRelations

namespace OAI.Geometry.ExoticSphere.PeripheralRelations

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth CableGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient SeamRelations BarHolonomy.MatchRelations BarHolonomy
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open PunctureHolonomy.CircleProduct hiding fiber
open MulAut (conj)
open scoped PathOrder ContDiff
noncomputable section
set_option synthInstance.maxSize 8192
variable {G : Type*} [Group G] (U : Transport Unfilled.FilledSpace G)

structure Compatible : Prop where
  along_slot : ∀ i w, PeripheralRelations.holonomy U (source.index i) w = PeripheralRelations.holonomy U (target.index i) (transform (target.matrix i) w)

namespace Compatible
variable {U} (D : Compatible U)
include D

lemma fiber0_0 : peripheral0 U 0 1 firstAxis = peripheral3 U 0 1 secondAxis := by
  have k := D.along_slot 0 firstAxis
  rw [show source.index 0 = port0 0 from rfl, show target.index 0 = port3 0 from rfl,
    show transform (target.matrix 0) firstAxis=secondAxis from by decide, holonomy_port0, holonomy_port3] at k
  exact k

lemma leg1_2 : peripheral1 U 2 1 secondAxis = peripheral3 U 1 1 secondAxis := by
  have k := D.along_slot 1 secondAxis
  rw [show source.index 1 = port1 2 from rfl, show target.index 1 = port3 1 from rfl,
    show transform (target.matrix 1) secondAxis=secondAxis from by decide, holonomy_port1, holonomy_port3] at k
  exact k

lemma fiber1_2 : peripheral1 U 2 1 firstAxis = peripheral3 U 1 1 ((-1, 2) : BarHolonomy.Slope) := by
  have k := D.along_slot 1 firstAxis
  rw [show source.index 1 = port1 2 from rfl, show target.index 1 = port3 1 from rfl,
    show transform (target.matrix 1) firstAxis=((-1,2):BarHolonomy.Slope) from by decide, holonomy_port1, holonomy_port3] at k
  exact k

lemma leg2_2 : peripheral2 U 2 1 secondAxis = peripheral3 U 2 1 secondAxis := by
  have k := D.along_slot 2 secondAxis
  rw [show source.index 2 = port2 2 from rfl, show target.index 2 = port3 2 from rfl,
    show transform (target.matrix 2) secondAxis=secondAxis from by decide, holonomy_port2, holonomy_port3] at k
  exact k

lemma fiber0_1 : peripheral0 U 1 1 firstAxis = peripheral6 U 0 1 secondAxis := by
  have k := D.along_slot 3 firstAxis
  rw [show source.index 3 = port0 1 from rfl, show target.index 3 = port6 0 from rfl,
    show transform (target.matrix 3) firstAxis=secondAxis from by decide, holonomy_port0, holonomy_port6] at k
  exact k

lemma leg1_0 : peripheral1 U 0 1 secondAxis = peripheral4 U 0 1 firstAxis := by
  have k := D.along_slot 4 secondAxis
  rw [show source.index 4 = port1 0 from rfl, show target.index 4 = port4 0 from rfl,
    show transform (target.matrix 4) secondAxis=firstAxis from by decide, holonomy_port1, holonomy_port4] at k
  exact k

lemma fiber1_0 : peripheral1 U 0 1 firstAxis = peripheral4 U 0 1 secondAxis := by
  have k := D.along_slot 4 firstAxis
  rw [show source.index 4 = port1 0 from rfl, show target.index 4 = port4 0 from rfl,
    show transform (target.matrix 4) firstAxis=secondAxis from by decide, holonomy_port1, holonomy_port4] at k
  exact k

lemma leg2_0 : peripheral2 U 0 1 secondAxis = peripheral4 U 1 1 firstAxis := by
  have k := D.along_slot 5 secondAxis
  rw [show source.index 5 = port2 0 from rfl, show target.index 5 = port4 1 from rfl,
    show transform (target.matrix 5) secondAxis=firstAxis from by decide, holonomy_port2, holonomy_port4] at k
  exact k

lemma fiber2_0 : peripheral2 U 0 1 firstAxis = peripheral4 U 1 1 secondAxis := by
  have k := D.along_slot 5 firstAxis
  rw [show source.index 5 = port2 0 from rfl, show target.index 5 = port4 1 from rfl,
    show transform (target.matrix 5) firstAxis=secondAxis from by decide, holonomy_port2, holonomy_port4] at k
  exact k

lemma fiber0_2 : peripheral0 U 2 1 firstAxis = peripheral5 U 0 1 secondAxis := by
  have k := D.along_slot 6 firstAxis
  rw [show source.index 6 = port0 2 from rfl, show target.index 6 = port5 0 from rfl,
    show transform (target.matrix 6) firstAxis=secondAxis from by decide, holonomy_port0, holonomy_port5] at k
  exact k

lemma leg1_1 : peripheral1 U 1 1 secondAxis = peripheral7 U 1 1 firstAxis := by
  have k := D.along_slot 7 secondAxis
  rw [show source.index 7 = port1 1 from rfl, show target.index 7 = port7 0 from rfl,
    show transform (target.matrix 7) secondAxis=firstAxis from by decide, holonomy_port1, holonomy_port7] at k
  exact k

lemma fiber1_1 : peripheral1 U 1 1 firstAxis = peripheral7 U 1 1 secondAxis := by
  have k := D.along_slot 7 firstAxis
  rw [show source.index 7 = port1 1 from rfl, show target.index 7 = port7 0 from rfl,
    show transform (target.matrix 7) firstAxis=secondAxis from by decide, holonomy_port1, holonomy_port7] at k
  exact k

lemma leg2_1 : peripheral2 U 1 1 secondAxis = peripheral5 U 1 1 firstAxis := by
  have k := D.along_slot 8 secondAxis
  rw [show source.index 8 = port2 1 from rfl, show target.index 8 = port5 1 from rfl,
    show transform (target.matrix 8) secondAxis=firstAxis from by decide, holonomy_port2, holonomy_port5] at k
  exact k

lemma fiber2_1 : peripheral2 U 1 1 firstAxis = peripheral5 U 1 1 secondAxis := by
  have k := D.along_slot 8 firstAxis
  rw [show source.index 8 = port2 1 from rfl, show target.index 8 = port5 1 from rfl,
    show transform (target.matrix 8) firstAxis=secondAxis from by decide, holonomy_port2, holonomy_port5] at k
  exact k

lemma leg6_1 : peripheral6 U 2 1 secondAxis = peripheral4 U 2 1 firstAxis := by
  have k := D.along_slot 9 secondAxis
  rw [show source.index 9 = port6 1 from rfl, show target.index 9 = port4 2 from rfl,
    show transform (target.matrix 9) secondAxis=firstAxis from by decide, holonomy_port6, holonomy_port4] at k
  exact k

lemma fiber6_1 : peripheral6 U 2 1 firstAxis = peripheral4 U 2 1 secondAxis := by
  have k := D.along_slot 9 firstAxis
  rw [show source.index 9 = port6 1 from rfl, show target.index 9 = port4 2 from rfl,
    show transform (target.matrix 9) firstAxis=secondAxis from by decide, holonomy_port6, holonomy_port4] at k
  exact k

lemma leg7_1 : peripheral7 U 2 1 secondAxis = peripheral5 U 2 1 firstAxis := by
  have k := D.along_slot 10 secondAxis
  rw [show source.index 10 = port7 1 from rfl, show target.index 10 = port5 2 from rfl,
    show transform (target.matrix 10) secondAxis=firstAxis from by decide, holonomy_port7, holonomy_port5] at k
  exact k

lemma fiber7_1 : peripheral7 U 2 1 firstAxis = peripheral5 U 2 1 secondAxis := by
  have k := D.along_slot 10 firstAxis
  rw [show source.index 10 = port7 1 from rfl, show target.index 10 = port5 2 from rfl,
    show transform (target.matrix 10) firstAxis=secondAxis from by decide, holonomy_port7, holonomy_port5] at k
  exact k

end Compatible
end

end OAI.Geometry.ExoticSphere.PeripheralRelations
