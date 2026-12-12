import OAI.Geometry.ExoticSphere.BoundaryTransport

/-!
Circling B exchanges the two moving punctures by a half-turn. The resulting conjugations preserve
their product and fix the meridian of the third puncture.
-/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures FiberPath
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations BarHolonomy.Cable Generators
  BoundaryTransport BarHolonomy Lattice.CuspB
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

-- Mapping node geometry.
abbrev nodeTorus : C(Manifold.TorusModel.Torus, region B) :=
  embed6.comp ((TorusHolonomy.boundaryInclusion product6 (AttachingRegions.shearCharts height6)
        2).comp (inducedMap nodeMatrix))

abbrev secondCircle (u : Circle) : OAI.Geometry.Manifold.TorusModel.Torus := (1, u)

lemma nodeTorus_apply (x : Manifold.TorusModel.Torus) :
    (MonodromyB.nodeTorus x).val = (x.1, nodeRadius • (x.2 : ℂ)) := by
  have E (v : Manifold.TorusModel.Torus) :
      TorusHolonomy.boundaryInclusion product6 (AttachingRegions.shearCharts height6) 2 v =
        cableCollar v 0 := by
    have h (x : Manifold.TorusModel.Torus) : (TorusMatrix.shear (height6 2)).act x = x := by
      change (TorusMatrix.shear (0 : ℤ)).act x = x; simp [TorusMatrix.act, TorusMatrix.shear]
    exact congrArg (fun x => cableCollar x 0) (h v)
  have k := (CuspB.includeCable_node x 0).trans (CuspB.nodeChart_apply x _)
  rw [Band.neg_zero] at k; refine (congrArg includeCable (E (nodeMatrix.act x))).trans (k.trans ?_)
  exact Prod.ext rfl (congrArg (nodeRadius • ·) (thickness.outward_zero x.2))

lemma base_angle (u : Circle) : (MonodromyB.nodeTorus (secondCircle u)).val.1 = 1 :=
  congrArg Prod.fst (nodeTorus_apply _)

def nodeCircle := fiberB.toPlane (MonodromyB.nodeTorus.comp (rightSlice (1 : Circle))) base_angle

abbrev fiberTransport := FiberPath.fiberTransport 0 T

abbrev cuspTransport := BoundaryTransport.cuspTransport T portsB

abbrev nodeTransport := (MonodromyB.cuspTransport T).pull MonodromyB.nodeTorus

lemma pullback_node :
    (nodeTransport T).pull (rightSlice (1 : Circle)) = (MonodromyB.fiberTransport T).pull
      nodeCircle :=
  fiberB.pullback_eq T (f := MonodromyB.nodeTorus.comp (rightSlice _)) base_angle

lemma isCircle_node : IsCircle nodeCircle 0 nodeRadius := by
  constructor
  · norm_num [nodeRadius]
  intro z; rw [Complex.ofReal_zero, zero_add]; exact congrArg Prod.snd (nodeTorus_apply (secondCircle z))

lemma pos0 : (FiberPath.punctures 0).puncture 0 = -radiusB := by
  dsimp only [FiberPath.punctures, realPositions]; rw [r0_start]; simp [radiusB]

lemma pos1 : (FiberPath.punctures 0).puncture 1 = radiusB := by
  unfold FiberPath.punctures realPositions; dsimp only; rw [r1_start]; rfl

lemma pos2 : (FiberPath.punctures 0).puncture 2 = 1 := by
  unfold FiberPath.punctures realPositions; dsimp only; rw [r2_start]; rfl

lemma gap0 (x : ℝ) (h : x < -radiusB) : (FiberPath.punctures 0).InGap 0 x := by
  intro j; refine ⟨fun p => (not_lt_of_ge (Fin.zero_le _) p).elim, fun _ => ?_⟩; rw [← pos0] at h; exact h.trans_le ((FiberPath.punctures 0).puncture_strictMono.monotone (Fin.zero_le j))

lemma gap1 (x : ℝ) (e : -radiusB < x) (l : x < radiusB) : (FiberPath.punctures 0).InGap 1 x := by
  intro j; constructor
  · intro h; obtain rfl : j = 0 := Fin.ext (show j.val = 0 from Nat.lt_one_iff.mp (show j.val < 1 from h)); rw [pos0]; exact e
  intro h; rw [←pos1] at l; exact l.trans_le ((FiberPath.punctures 0).puncture_strictMono.monotone (show 1 ≤ j from h))

lemma gap2 (x : ℝ) (e : radiusB < x) (l : x < 1) : (FiberPath.punctures 0).InGap 2 x := by
  intro j; constructor
  · intro h; rw [←pos1] at e; exact lt_of_le_of_lt ((FiberPath.punctures 0).puncture_strictMono.monotone (show j ≤ 1 from Nat.le_of_lt_succ (show j.val < 2 from h))) e
  intro h; obtain rfl : j = 2 := Fin.ext (by have k : 2 ≤ j.val := h; change j.val = 2; omega); rw [pos2]; exact l

lemma gap3 (x : ℝ) (h : 1 < x) : (FiberPath.punctures 0).InGap 3 x := by
  intro j; refine ⟨fun _ => ?_, fun k => ?_⟩
  · rw [←pos2] at h; exact lt_of_le_of_lt ((FiberPath.punctures 0).puncture_strictMono.monotone (show j ≤ 2 from Nat.le_of_lt_succ j.isLt)) h
  have p : 3 ≤ j.val := k; omega

lemma left_gap : (FiberPath.punctures 0).InGap 0 (nodeCircle negOne : ℂ).re := by
  rw [isCircle_node.base_neg]; exact gap0 _ (by simp; norm_num [radiusB, nodeRadius])

lemma right_gap : (FiberPath.punctures 0).InGap 2 (nodeCircle 1 : ℂ).re := by
  rw [isCircle_node.base_one]; exact gap2 _ (by simp; norm_num [radiusB, nodeRadius]) (by simp; norm_num [nodeRadius])

def radialCoord (t : I) := lerp (-8) (-nodeRadius) t

lemma radialCoord_mem (t : I) : radialCoord t ∈ Icc (-8) (-nodeRadius) := by
  unfold radialCoord lerp nodeRadius; constructor <;> linarith only [t.2.1, t.2.2]

lemma segment_mem (z : Circle) (x : ℂ) (l : epsilon ≤ ‖x-1‖) (r : nodeRadius ≤ ‖x‖) (k : ‖x‖ ≤ 16) :
    (z, x) ∈ region B :=
  (outer_range (z, x)).1
  ((nodePants.mem_range_iff (z, x)).2 (show epsilon ≤ _ ∧ ‖x‖ ≤ 16 ∧ nodeRadius ≤
        _ from ⟨l, k, show nodeRadius ≤ ‖x-0‖ from (sub_zero x).symm ▸ r⟩)) |>.1

lemma radialCoord_mem_cusp (z : Circle) (t : I) : (z, (radialCoord t : ℂ)) ∈ region B := by
  have l := radialCoord_mem t; obtain ⟨p, q⟩ := l
  apply MonodromyB.segment_mem
  · rw [←Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]; unfold epsilon; unfold nodeRadius at q; linarith only [q]
    unfold nodeRadius at q; linarith only [q]
  all_goals rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by unfold nodeRadius at q; linarith)]; linarith

def radialFamily : C(I×Circle, region B) :=
  ⟨fun t => ⟨_, radialCoord_mem_cusp t.2 t.1⟩, by unfold radialCoord; fun_prop⟩

def sectionMap : C(Circle, region B) := radialFamily.comp (rightSlice (0 : I))

lemma sectionMap_apply (x : Circle) : (sectionMap x).val = (x, sectionPoint) :=
  Prod.ext rfl
    (by change (↑(lerp _ _ 0) : ℂ) = sectionPoint; rw [lerp_zero]; unfold sectionPoint; norm_num)

lemma radialFamily_one (x : Circle) : radialFamily (1, x) = MonodromyB.nodeTorus (x, negOne) := by
  apply Subtype.ext; rw [nodeTorus_apply]; change (x, ((lerp _ _ 1 : ℝ) : ℂ)) = (x, nodeRadius • _); rw [lerp_one, coe_negOne]; simp

def toNode : sectionMap.Homotopy (MonodromyB.nodeTorus.comp (leftSlice negOne)) := { toFun v := radialFamily v, map_zero_left := fun x => rfl, map_one_left := radialFamily_one }

abbrev radialPath : Path (sectionMap 1) (MonodromyB.nodeTorus (1, negOne)) :=
  ⟨flow toNode 1, toNode.map_zero_left _, toNode.map_one_left _⟩

lemma section_eq :
    (WesternHolonomy.project.sectionMap.comp (leg pants B)) =
      (cuspInclusion portsB).comp sectionMap := by
  apply ContinuousMap.ext; intro x; apply Subtype.ext; change _ = (cuspInclusion _ (sectionMap x)).val; rw [cuspInclusion_apply, sectionMap_apply]; rfl

lemma walk_radialPath :
    (MonodromyB.cuspTransport T).walk radialPath = upperTransport (MonodromyB.fiberTransport T)
      (nodeCircle negOne) := by
  have l :
      FiberPath.inclusion 0 (FiberPath.punctures 0).basePoint = fiberB.inclusion (sectionMap 1) :=
    (inclusion_basePoint 0).trans (((congrArg WesternHolonomy.project.sectionMap
            connectingPath.source).trans (DFunLike.congr_fun section_eq (1 : Circle))))
  have r :
      FiberPath.inclusion 0 (nodeCircle negOne) = fiberB.inclusion
        (MonodromyB.nodeTorus (1, negOne)) :=
    fiberB.inclusion_coord (MonodromyB.nodeTorus (secondCircle negOne)) (base_angle _)
  exact (fiberB.walk_in_halfPlane T l r radialPath (fun _ => rfl) (b := true) (fun _ => show 0 ≤
        sign true*0 by simp)).symm

abbrev toNodeTransport (u : Circle) := upperTransport (MonodromyB.fiberTransport T) (nodeCircle u)

def baseHolonomy := Pants.meridian (T.pull WesternHolonomy.project.sectionMap) B 1

def nodeFiber (u : Circle) := TorusHolonomy.holonomy (nodeTransport T) (secondCircle u) firstAxis

lemma base_eq_left : baseHolonomy T = conj (toNodeTransport T negOne) (nodeFiber T negOne) := by
  unfold baseHolonomy toNodeTransport Pants.meridian; unfold nodeFiber; rw [pull_comp, section_eq, ←pull_comp]; rw [holonomy_first, ←walk_radialPath];
  have h :=
    (Gauge.homotopy (MonodromyB.cuspTransport T) toNode).eval (Path.Homotopic.Quotient.mk
        (circleLoop 1 (1 : Circle)))
  exact h

lemma fiber_conj (x y : Circle) (p : PathClass x y) :
    nodeFiber T x = conj ((nodeTransport T).eval (p.map (rightSlice (1 : Circle))))
      (nodeFiber T y) :=
    holonomy_rebase (nodeTransport T) (secondCircle x) (secondCircle y)
      (p.map (rightSlice (1 : Circle))) _

abbrev upperArcTransport :=
  (nodeTransport T).walk (TorusHolonomy.upperArc.map (rightSlice (1 : Circle)).continuous)

lemma transport_upperArc :
    transportIn (MonodromyB.fiberTransport T) true (nodeCircle 1) (nodeCircle negOne) =
      upperArcTransport T := by
  rw [transportIn_eq_walk _ (p := TorusHolonomy.upperArc.map nodeCircle.continuous) (fun u => isCircle_node.upper_mem _ (upperArc_im_nonneg u))]; exact congrArg
    (fun u => Transport.walk u TorusHolonomy.upperArc) (pullback_node T).symm

lemma transport_right_mul : toNodeTransport T 1*upperArcTransport T = toNodeTransport T negOne := by
  rw [←transport_upperArc]
  exact transportIn_trans _ ((FiberPath.punctures 0).gapPoint_mem_slitPlane true 0)
    ((FiberPath.punctures 0).mem_of_gap true right_gap) ((FiberPath.punctures 0).mem_of_gap true
      left_gap)

lemma base_eq_right : baseHolonomy T = conj (toNodeTransport T 1) (nodeFiber T 1) := by
  rw [base_eq_left T, fiber_conj T 1 _ (Path.Homotopic.Quotient.mk upperArc)]; rw [←GroupTheory.ParitySubgroup.conj_comp_apply]
  change _ = conj (toNodeTransport T 1 * upperArcTransport T) _; rw [transport_right_mul]

abbrev nodeBase : OAI.Geometry.Manifold.TorusModel.Torus := nodeMatrix.act (secondCircle negOne)

abbrev pieceTransport6 := (MonodromyB.cuspTransport T).pull embed6

lemma nodeFiber_eq_section6 :
    nodeFiber T negOne = peripheral (pieceTransport6 T) product6
      (AttachingRegions.shearCharts height6) 2 nodeBase secondAxis := by
  have k : transform nodeMatrix firstAxis=secondAxis := by decide
  unfold nodeFiber nodeTransport MonodromyB.nodeTorus pieceTransport6 peripheral
  rw [← pull_comp, ← pull_comp]
  erw [holonomy_transform, k]

lemma meridians_eq_node :
    RealPunctures.meridian (MonodromyB.fiberTransport T) 0*RealPunctures.meridian
      (MonodromyB.fiberTransport T) 1 =
    conj (toNodeTransport T negOne) (TorusHolonomy.holonomy (nodeTransport T)
        (secondCircle negOne) secondAxis) := by
  rw [holonomy_second]
  rw [pullback_node]
  change intervalHolonomy (MonodromyB.fiberTransport T) 0 1*intervalHolonomy
    (MonodromyB.fiberTransport T) 1 2 = _
  rw [intervalHolonomy_trans]; exact (isCircle_node.conjugate_holonomy (MonodromyB.fiberTransport T) (gap0 (0-nodeRadius) (by norm_num [nodeRadius, radiusB]))
     (gap2 (0+nodeRadius) (by norm_num [nodeRadius,radiusB]) (by norm_num [nodeRadius]))).symm

lemma commute_product :
    Commute (baseHolonomy T) (RealPunctures.meridian (MonodromyB.fiberTransport T) 0 *
        RealPunctures.meridian (MonodromyB.fiberTransport T) 1) := by
  rw [meridians_eq_node, base_eq_left]; exact (holonomy_commute (nodeTransport T) (secondCircle negOne) firstAxis secondAxis).map _

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB

/-! ## A passage across the half rotation -/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures FiberPath Manifold.Surface.PolarCoordinates
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations Generators BoundaryTransport
  BarHolonomy Lattice.CuspB
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

def diagonalSlope (z : Circle) : OAI.Geometry.Manifold.TorusModel.Torus := (circleSquare z, z)

def nodeSlope (z : Circle) := nodeMatrix.act (diagonalSlope z)

namespace MovingPunctures

lemma mem_range_of_bounds (x : Circle) (z : ℂ) (k : ‖z‖ ≤ nodeRadius)
    (h : ∀ u : Circle, circleSquare u = x → epsilon ≤ ‖z-centerB u‖) (l : epsilon ≤ ‖z‖) :
    (x, z) ∈ range includeCable :=
  (cable_range _).2 (by
  rw [region_B]; refine ⟨⟨?_, k.trans (by norm_num [nodeRadius]), h⟩, l, k⟩
  change epsilon ≤ ‖z-1‖; rw [norm_sub_rev]; apply le_trans _ (norm_sub_norm_le ..); rw [norm_one]; unfold epsilon; unfold nodeRadius at k; linarith)

lemma norm_center (z : Circle) : ‖centerB z‖ = radiusB := by
  rw [centerB, Manifold.Surface.norm_ray, abs_of_pos (by norm_num [radiusB])]

lemma mem_range_of_radius (z : ℂ) (h : radiusB+epsilon ≤ ‖z‖) (k : ‖z‖ ≤ nodeRadius) (u : Circle) :
    (u, z) ∈ range includeCable :=
  mem_range_of_bounds _ _ k (fun t _ => le_trans (by linarith only [norm_center t, h])
      (norm_sub_norm_le z (centerB t))) (le_trans
      (by linarith only [show 0 < radiusB by norm_num [radiusB]]) h)

lemma eq_or_eq_neg (z u : Circle) (k : circleSquare z = circleSquare u) : z = u ∨ z = -u := by
  have e : square z.val = square u.val :=
    (square_coe z).trans (Eq.trans (congrArg ((↑) : Circle→ℂ) k) (square_coe u).symm)
  exact (square_eq_iff.mp e).imp (fun e => Circle.coe_injective e) (fun e => Circle.coe_injective e)

def meridianPoint (z u : Circle) := centerB z + epsilon • (↑(z*u) : ℂ)

lemma meridian_mem (z u : Circle) :
    ((circleSquare z, meridianPoint z u) : CirclePlane) ∈ range includeCable := by
  have H : ‖meridianPoint z u-centerB z‖=epsilon := by rw [meridianPoint,add_sub_cancel_left,Manifold.Surface.norm_ray,abs_of_pos (by norm_num [epsilon])]
  have E : radiusB-epsilon ≤ ‖meridianPoint z u‖ ∧ ‖meridianPoint z u‖ ≤ radiusB+epsilon := by
    have Gg := abs_norm_sub_norm_le (meridianPoint z u) (centerB z); rw [H, norm_center, abs_le] at Gg; constructor <;> linarith [Gg.1, Gg.2]
  have i := E.1; have j := E.2; refine mem_range_of_bounds _ _ (j.trans (by norm_num [radiusB, epsilon, nodeRadius])) ?_ (le_trans (by norm_num [radiusB, epsilon]) i)
  intro x k; rcases eq_or_eq_neg x z k with e|e
  · rw [e, H]
  · rw [e]; have t : ‖centerB (-z)-centerB z‖ = 2*radiusB := by
      rw [show centerB (-z)-centerB z = (-2 : ℝ) • centerB z from by unfold centerB; push_cast; simp only [smul_neg]; simp_rw [real_smul_eq_mul]; push_cast; ring]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          norm_center]
    have p := dist_triangle (centerB (-z)) (meridianPoint z u) (centerB z)
    rw [dist_eq_norm, t, dist_eq_norm, norm_sub_rev (centerB _), dist_eq_norm, H] at p
    linarith only [p, (by norm_num [epsilon, radiusB] : (epsilon : ℝ) ≤ radiusB)]

def radialCoord (t : I) := lerp nodeRadius (radiusB+epsilon) t

def connectorPoint (t : I) (z : Circle) : CirclePlane :=
  (circleSquare z, MovingPunctures.radialCoord t • (z : ℂ))

lemma radial_bounds (t : I) :
    radiusB+epsilon ≤ MovingPunctures.radialCoord t ∧ MovingPunctures.radialCoord t ≤
      nodeRadius := by
  unfold MovingPunctures.radialCoord lerp nodeRadius radiusB epsilon; constructor <;> linarith only [t.2.1, t.2.2]

lemma norm_connector (t : I) (z : Circle) :
    ‖(connectorPoint t z).2‖ = MovingPunctures.radialCoord t :=
  Eq.trans (Manifold.Surface.norm_ray ..) (abs_of_nonneg (le_trans (by norm_num [radiusB, epsilon])
        (radial_bounds t).1))

lemma connector_mem (t : I) (z : Circle) : connectorPoint t z ∈ range includeCable :=
  mem_range_of_radius _ ((norm_connector t z).symm ▸ (radial_bounds t).1)
    ((norm_connector t z).symm ▸ (radial_bounds t).2) _

def diagonalNode (a : Circle) := node6 (nodeSlope a)

def pieceInclusion :=
  (⟨includeCable, (RotatingPants.Profile.embed_closedEmbedding ..).continuous⟩ :
      C(Space cable6Holes, CirclePlane))

lemma isEmbedding : IsEmbedding pieceInclusion :=
  (cableProfile.embed_closedEmbedding true).isEmbedding

def diagonalImage (z : Circle) := nodeTorus (diagonalSlope z)

@[simp] lemma diagonalNode_image (x : Circle) : embed6 (diagonalNode x) = diagonalImage x := rfl

def connectorLift : C(I × Circle, Space cable6Holes) :=
  liftsInto isEmbedding
    (⟨uncurry
        connectorPoint, by unfold uncurry connectorPoint circleSquare MovingPunctures.radialCoord; fun_prop⟩ :
      C(I × Circle, CirclePlane)) fun p => connector_mem p.1 p.2

lemma connectorLift_apply (v : I × Circle) :
    (embed6 (connectorLift v)).val = connectorPoint v.1 v.2 :=
  of_liftsInto isEmbedding _ _ v

def meridianLift : C(Manifold.TorusModel.Torus, Space cable6Holes) :=
  liftsInto isEmbedding (⟨fun (z, u) => (circleSquare z,
          meridianPoint z u), by unfold meridianPoint centerB circleSquare; fun_prop⟩ :
      C(Manifold.TorusModel.Torus, CirclePlane)) fun v => meridian_mem v.1 v.2

lemma meridianLift_apply (x : Manifold.TorusModel.Torus) :
    (embed6 (meridianLift x)).val = (circleSquare x.1, meridianPoint x.1 x.2) :=
  of_liftsInto isEmbedding ..

lemma connectorLift_zero (x : Circle) : connectorLift (0, x) = diagonalNode x := by
  apply isEmbedding.injective; change (embed6 (connectorLift _)).val = (embed6 _).val; rw [connectorLift_apply, diagonalNode_image, diagonalImage, nodeTorus_apply, connectorPoint, MovingPunctures.radialCoord, lerp_zero]; rfl

lemma connectorLift_one (x : Circle) : connectorLift (1, x) = meridianLift (x, 1) := by
  apply isEmbedding.injective; change (embed6 (connectorLift _)).val = (embed6 _).val; rw [connectorLift_apply, meridianLift_apply, connectorPoint, MovingPunctures.radialCoord, lerp_one]; simp [meridianPoint, centerB, add_smul]

def diagonalMap : C(Circle, Space cable6Holes) := ⟨diagonalNode, by
  let Q : Continuous diagonalSlope := by unfold diagonalSlope circleSquare; fun_prop
  exact (node6.continuous.comp (nodeMatrix.diffeomorph.continuous.comp Q))⟩

def connectorHomotopy : diagonalMap.Homotopy (meridianLift.comp (leftSlice 1)) := { toFun v := connectorLift v, map_zero_left := connectorLift_zero, map_one_left := connectorLift_one }

end MovingPunctures
end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB

/-! ## Braid generator rotation -- the based proof -/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures FiberPath Manifold.Surface.PolarCoordinates
open Sum (inl inr)
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations Generators BoundaryTransport
  BarHolonomy Lattice.CuspB _root_.OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB.MovingPunctures
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

abbrev meridianCircle (v : Circle) := embed6.comp (MovingPunctures.meridianLift.comp (rightSlice v))

lemma meridianCircle_base (v z : Circle) : (meridianCircle v z).val.1 = circleSquare v :=
  congrArg Prod.fst (meridianLift_apply (v, z))

lemma meridianCircle_fiber (v z : Circle) : (meridianCircle v z).val.2 = meridianPoint v z :=
  congrArg Prod.snd (meridianLift_apply (v, z))

lemma sq_one : circleSquare 1 = 1 := one_mul _

abbrev negativeCircle := meridianCircle negOne

def halfTurn : C(Circle, Circle) := ⟨fun t => negOne*t, continuous_const.mul continuous_id⟩

@[simp] lemma halfTurn_negOne : halfTurn negOne = 1 := negOne_sq

@[simp] lemma halfTurn_one : halfTurn 1 = negOne := mul_one _

def circleP :=
  fiberB.toPlane (negativeCircle.comp halfTurn) (fun _ => (meridianCircle_base negOne _).trans
      negOne_sq)

def circleQ := fiberB.toPlane (meridianCircle 1) (fun _ => (meridianCircle_base 1 _).trans sq_one)

lemma isCircle_P : IsCircle circleP (-radiusB) epsilon := by
  constructor; · norm_num [epsilon]
  intro z; change (meridianCircle negOne _).val.2 = _; rw [meridianCircle_fiber]; unfold meridianPoint centerB
  rw [coe_negOne, show negOne * halfTurn z = z from Eq.trans (mul_assoc negOne negOne z).symm (by rw [(show negOne * negOne = 1 from negOne_sq), one_mul])]; congr 1; simp

lemma isCircle_Q : IsCircle circleQ radiusB epsilon := by
  constructor; · norm_num [epsilon]
  intro z; change (meridianCircle 1 _).val.2 = _; rw [meridianCircle_fiber]; unfold meridianPoint centerB; simp

def connector (v : Circle) : Path (diagonalNode v) (MovingPunctures.meridianLift (v, 1)) :=
  ⟨flow connectorHomotopy v, connectorHomotopy.map_zero_left _, connectorHomotopy.map_one_left _⟩

def connectorTransport (v : Circle) := (pieceTransport6 T).walk (connector v)

lemma connectorTransport_eq (u : Circle) (H : circleSquare u = 1) (K : (u : ℂ).im = 0) :
    connectorTransport T u = transportIn (MonodromyB.fiberTransport T) true (nodeCircle u)
      (fiberB.planeCoord (meridianCircle u 1) ((meridianCircle_base u 1).trans H)) := by
  refine (fiberB.walk_in_halfPlane T (p := embed6 (diagonalNode u))
      (q := embed6 (MovingPunctures.meridianLift (u, 1))) ?_ ?_
      ((connector u).map embed6.continuous) ?_ ?_).symm
  · have e : diagonalImage u = nodeTorus (secondCircle u) :=
      congrArg nodeTorus (Prod.ext H rfl : diagonalSlope u = secondCircle u)
    rw [diagonalNode_image, e]; exact fiberB.inclusion_coord _ (base_angle u)
  · exact fiberB.inclusion_coord (meridianCircle u 1) ((meridianCircle_base u 1).trans H)
  · intro t; change (embed6 (connectorLift (t, u))).val.1 = _; rw [connectorLift_apply]; exact H
  intro t; change 0 ≤ sign true*(embed6 (connectorLift (t, u))).val.2.im; rw [connectorLift_apply]; simp [MovingPunctures.connectorPoint, K]

lemma connector_left :
    connectorTransport T negOne = transportIn (MonodromyB.fiberTransport T) true (nodeCircle negOne)
      (circleP negOne) := by
  rw [connectorTransport_eq T negOne negOne_sq (by simp [coe_negOne])]; congr 1; apply Subtype.ext
  change (meridianCircle negOne 1).val.2 = (meridianCircle negOne (halfTurn negOne)).val.2; rw [halfTurn_negOne]

lemma connector_right :
    connectorTransport T 1 = transportIn (MonodromyB.fiberTransport T) true (nodeCircle 1)
      (circleQ 1) :=
  connectorTransport_eq T _ sq_one (by simp)

def circleHolonomy (v : Circle) :=
  TorusHolonomy.circleHolonomy ((MonodromyB.cuspTransport T).pull (meridianCircle v)) 1 1

lemma circleHolonomy_left :
    MonodromyB.circleHolonomy T negOne = TorusHolonomy.circleHolonomy
      ((MonodromyB.fiberTransport T).pull circleP) negOne 1 := by
  have e (z) : ((negativeCircle.comp halfTurn) z).val.1 = 1 :=
    (meridianCircle_base negOne _).trans negOne_sq
  rw [circleP, ←fiberB.pullback_eq T (f := negativeCircle.comp halfTurn) e]; unfold MonodromyB.circleHolonomy
  let S := (MonodromyB.cuspTransport T).pull negativeCircle; change S.walk _ = _
  refine walk_eq (p := circleLoop 1 (1 : Circle)) (q := (circleLoop 1 negOne).map
      halfTurn.continuous) S ?_
  intro t; change circleLoop 1 (1 : Circle) t = negOne * circleLoop 1 negOne t; rw [circleLoop_one, circleLoop_one, ←mul_assoc, (show negOne*negOne = 1 from negOne_sq)]

lemma circleHolonomy_right :
    MonodromyB.circleHolonomy T 1 = TorusHolonomy.circleHolonomy
      ((MonodromyB.fiberTransport T).pull circleQ) 1 1 := by
  unfold MonodromyB.circleHolonomy circleQ; rw [← fiberB.pullback_eq]; rfl

def basedMeridian (v : Circle) : PathClass (diagonalNode v) (diagonalNode v) := let a := Path.Homotopic.Quotient.mk (connector v)
  a ◇> ((Path.Homotopic.Quotient.mk (circleLoop 1 (1 : Circle))).map
      (MovingPunctures.meridianLift.comp (rightSlice v))) ◇> a.symm

def meridianHolonomy (u : Circle) := (pieceTransport6 T).eval (basedMeridian u)

lemma meridianHolonomy_conj (v : Circle) :
    meridianHolonomy T v = conj (connectorTransport T v) (MonodromyB.circleHolonomy T v) := by
  unfold meridianHolonomy; dsimp only [basedMeridian]; erw [eval_trans, eval_trans, eval_symm, ←pull_eval]; rfl

lemma left_gap_P : (FiberPath.punctures 0).InGap 0 (-radiusB-epsilon) :=
  gap0 _ (by norm_num [radiusB, epsilon])

lemma right_gap_P : (FiberPath.punctures 0).InGap 1 (-radiusB+epsilon) :=
  gap1 _ (by norm_num [radiusB, epsilon]) (by norm_num [radiusB, epsilon])

lemma left_gap_Q : (FiberPath.punctures 0).InGap 1 (radiusB-epsilon) :=
  gap1 _ (by norm_num [radiusB, epsilon]) (by norm_num [radiusB, epsilon])

lemma right_gap_Q : (FiberPath.punctures 0).InGap 2 (radiusB+epsilon) :=
  gap2 _ (by norm_num [radiusB, epsilon]) (by norm_num [radiusB, epsilon])

lemma meridian_P :
    conj (toNodeTransport T negOne) (meridianHolonomy T negOne) = RealPunctures.meridian
      (MonodromyB.fiberTransport T) 0 := by
  rw [meridianHolonomy_conj, ←GroupTheory.ParitySubgroup.conj_comp_apply, connector_left, circleHolonomy_left]; unfold toNodeTransport upperTransport
  have k : (FiberPath.punctures 0).InGap 0 (circleP negOne).val.re := by rw [isCircle_P.base_neg]; exact left_gap_P
  rw [transportIn_trans _ ((FiberPath.punctures 0).gapPoint_mem_slitPlane _ 0) ((FiberPath.punctures 0).mem_of_gap _ left_gap) ((FiberPath.punctures 0).mem_of_gap _ k)]; exact isCircle_P.conjugate_holonomy _ left_gap_P right_gap_P

lemma meridian_Q :
    conj (toNodeTransport T 1) (meridianHolonomy T 1) = RealPunctures.meridian
      (MonodromyB.fiberTransport T) 1 := by
  rw [meridianHolonomy_conj, ←GroupTheory.ParitySubgroup.conj_comp_apply, connector_right, circleHolonomy_right]; unfold toNodeTransport upperTransport
  have k : (FiberPath.punctures 0).InGap 2 (circleQ 1).val.re := by rw [isCircle_Q.base_one]; exact right_gap_Q
  rw [transportIn_trans _ ((FiberPath.punctures 0).gapPoint_mem_slitPlane _ 0)
      ((FiberPath.punctures 0).mem_of_gap _ right_gap) ((FiberPath.punctures 0).mem_of_gap _ k)]
  rw [← PunctureHolonomy.RealPunctures.holonomy_at_right _ isCircle_Q left_gap_Q right_gap_Q, transportIn_symm _ ((FiberPath.punctures 0).gapPoint_mem_slitPlane _ 0) ((FiberPath.punctures 0).mem_of_gap _ k), GroupTheory.ParitySubgroup.conj_inv_self_cancel]; rfl

lemma meridian_rebase (i j : Circle) (p : PathClass i j) :
    meridianHolonomy T i = conj (((pieceTransport6 T).pull diagonalMap).eval p)
      (meridianHolonomy T j) := by
  let M := pieceTransport6 T; let W := M.pull MovingPunctures.meridianLift
  have u :
      ((pieceTransport6 T).pull diagonalMap).eval p = connectorTransport T i*(W.eval
          (p.map (leftSlice (1 : Circle))))*(connectorTransport T j)⁻¹ := by
    change (M.pull diagonalMap).eval p = _; rw [(Gauge.homotopy M connectorHomotopy).eval]

    rw [← W.pull_eval]; rfl
  rw [meridianHolonomy_conj, meridianHolonomy_conj, u];
  let z : PathClass (1 : Circle) 1 := Path.Homotopic.Quotient.mk (circleLoop 1 (1 : Circle))
  have E :
      MonodromyB.circleHolonomy T i * W.eval (p.map (leftSlice (1 : Circle))) =
        W.eval (p.map (leftSlice (1 : Circle))) * MonodromyB.circleHolonomy T j := by
    have k := eval_rectangle W p z
    rw [←pull_eval W (rightSlice i), ←pull_eval W (rightSlice j)] at k; exact k.symm
  rw [eq_mul_inv_of_mul_eq E]; simp only [MulAut.conj_apply]; group

lemma diagonalSlope_upper (t : I) :
    diagonalSlope (upperArc t) = (circleLoop 1 (1 : Circle) t, upperArc t) := by
  refine Prod.ext ?_ rfl
  change circleSquare (upperArc t) = _; rw [upperArc_apply, circleSquare, ← Circle.exp_add, circleLoop_one, one_mul]; exact congrArg Circle.exp (by ring : _ = 2*Real.pi*t.val)

lemma walk_diagonal :
    ((pieceTransport6 T).pull diagonalMap).walk upperArc = nodeFiber T 1*upperArcTransport T := by
  have l :
      ((pieceTransport6 T).pull diagonalMap).walk upperArc = (nodeTransport T).walk
        ((circleLoop 1 (1 : Circle)).prod upperArc) := by
    apply congrArg (MonodromyB.cuspTransport T).read; exact ContinuousMap.ext (fun t => congrArg nodeTorus (diagonalSlope_upper t))
  rw [l, nodeFiber, holonomy_first]; change (nodeTransport T).eval (pairClass (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _)) = _
  rw [left_then_right, eval_trans, ←pull_eval (f := leftSlice (1 : Circle))]; rfl

lemma conjugate_Q :
    conj (baseHolonomy T)⁻¹ (RealPunctures.meridian (MonodromyB.fiberTransport T) 1) =
      RealPunctures.meridian (MonodromyB.fiberTransport T) 0 := by
  have e := meridian_rebase T _ _ (Path.Homotopic.Quotient.mk upperArc)
  change meridianHolonomy T 1 = conj (((pieceTransport6 T).pull diagonalMap).walk upperArc) (meridianHolonomy T negOne) at e; rw [walk_diagonal] at e
  rw [← meridian_P, ←meridian_Q, e, base_eq_right]
  rw [show toNodeTransport T negOne = _ from (transport_right_mul T).symm]; simp only [MulAut.conj_apply]; group

lemma conjugate_P :
    conj (baseHolonomy T)⁻¹ (RealPunctures.meridian (MonodromyB.fiberTransport T) 0) =
      RealPunctures.meridian (MonodromyB.fiberTransport T) 0*RealPunctures.meridian
      (MonodromyB.fiberTransport T) 1*(RealPunctures.meridian (MonodromyB.fiberTransport T)
        0)⁻¹ := by
  have E := GroupTheory.ParitySubgroup.conj_of_commute (commute_product T).inv_left; rw [map_mul (conj _), conjugate_Q] at E
  exact eq_mul_inv_of_mul_eq E

lemma exists_loop_P :
    ∃ p : PathClass (node6 nodeBase) (node6 nodeBase), conj (toNodeTransport T negOne)
      ((pieceTransport6 T).eval p) = RealPunctures.meridian (MonodromyB.fiberTransport T) 0 := by
  have k : diagonalNode negOne = node6 nodeBase :=
    congrArg node6 (congrArg nodeMatrix.act (Prod.ext negOne_sq rfl : diagonalSlope negOne =
          secondCircle negOne))
  rw [← k]; exact ⟨basedMeridian negOne, meridian_P T⟩

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB.FixedPuncture

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle Manifold.TorusGluing
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct Lattice.CableFilling Lattice.AttachingRegions Lattice.Pants
  Lattice.CollarWidth Lattice.HorizontalFace CableGluing
open Lattice.DoubleCover Lattice.PunctureCenters Manifold.Surface.Squaring PunctureHolonomy
  PunctureHolonomy.Pants PunctureHolonomy.RealPunctures FiberPath Manifold.Surface.PolarCoordinates
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.CollarGluing
  OAI.AlgebraicTopology.GroupoidVanKampen.Transport OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths
  Path.Homotopic.Quotient
open scoped PathOrder unitInterval ContDiff
open TorusHolonomy hiding Slope torusLoop
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations Generators BoundaryTransport
  BarHolonomy Lattice.CuspB _root_.OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB.MovingPunctures BarHolonomy.Cable
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

def boundaryTorus : C(Manifold.TorusModel.Torus, region B) :=
  embed4.comp (TorusHolonomy.boundaryInclusion (CircleProduct.body nodePants.pants)
      (CircleProduct.parametrization 3) 0)

lemma boundaryTorus_apply (x y : Circle) :
    (boundaryTorus (x, y)).val = (x, 1+epsilon • (y : ℂ)) := by
  refine (nodePants.fixed_collar (t := 0) (x, y)).trans (Prod.ext rfl ?_); change nodePants.fixedCenter+epsilon • thickness.outward (y, 0) = _; rw [thickness.outward_zero]; rfl

def circleY : C(Circle, FiberPath.plane 0) :=
  fiberB.toPlane (boundaryTorus.comp (rightSlice (1 : Circle))) (fun u => congrArg Prod.fst
      (boundaryTorus_apply 1 u))

lemma isCircle_Y : IsCircle circleY 1 epsilon :=
  ⟨by norm_num [epsilon], fun t => by rw [Complex.ofReal_one]; exact congrArg Prod.snd (boundaryTorus_apply 1 t)⟩

lemma inclusion_circleY (u : Circle) :
    FiberPath.inclusion 0 (circleY u) = cuspInclusion portsB (boundaryTorus (1, u)) :=
  fiberB.inclusion_coord (boundaryTorus (1, u)) (congrArg Prod.fst (boundaryTorus_apply 1 u))

def radialCoord (x : I) := lerp nodeRadius (1-epsilon) x

lemma radial_bounds (x : I) :
    nodeRadius ≤ FixedPuncture.radialCoord x ∧ FixedPuncture.radialCoord x ≤ 1-epsilon := by
  unfold FixedPuncture.radialCoord lerp nodeRadius epsilon; constructor <;> linarith only [x.2.1, x.2.2]

lemma radial_mem (a : Circle) (x : I) : (a, (↑(FixedPuncture.radialCoord x) : ℂ)) ∈ region B := by
  have l := (FixedPuncture.radial_bounds x).1; have k := (FixedPuncture.radial_bounds x).2
  have p : FixedPuncture.radialCoord x-1 ≤ 0 := by unfold epsilon at k; linarith only [k];
  apply MonodromyB.segment_mem; · rw [←Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos p]; linarith only [k]
  all_goals rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((by norm_num [nodeRadius] : 0 ≤ OAI.Geometry.ExoticSphere.Lattice.nodeRadius).trans l)]; linarith

def toPuncture :
    (MonodromyB.nodeTorus.comp (leftSlice (1 : Circle))).Homotopy
      (boundaryTorus.comp (leftSlice negOne)) where
  toFun v := ⟨_, radial_mem v.2 v.1⟩
  continuous_toFun := by unfold FixedPuncture.radialCoord; fun_prop
  map_zero_left x := by
    apply Subtype.ext; change (x, (↑(FixedPuncture.radialCoord 0) : ℂ)) = (MonodromyB.nodeTorus (x, 1)).val; rw [FixedPuncture.radialCoord, lerp_zero, nodeTorus_apply]; simp
  map_one_left x := by
    apply Subtype.ext; change (x, (↑(FixedPuncture.radialCoord 1) : ℂ)) = (boundaryTorus (x, negOne)).val; rw [FixedPuncture.radialCoord, lerp_one, boundaryTorus_apply, coe_negOne]; simp; ring

lemma transport_eq :
    transportIn (MonodromyB.fiberTransport T) true (nodeCircle 1) (circleY negOne) =
      (MonodromyB.cuspTransport T).read (flow toPuncture 1) := by
  let p : Path (MonodromyB.nodeTorus (1, 1)) (boundaryTorus (1, negOne)) :=
    ⟨flow toPuncture 1, toPuncture.map_zero_left _, toPuncture.map_one_left _⟩
  exact fiberB.walk_in_halfPlane T (fiberB.inclusion_coord (MonodromyB.nodeTorus _) (base_angle 1))
    (inclusion_circleY _) p (fun _ => rfl) (fun _ => show 0 ≤ sign true*0 by simp)

def connectorTransport :=
  transportIn (MonodromyB.fiberTransport T) true (nodeCircle 1) (circleY negOne)

lemma fiber_conj :
    nodeFiber T 1 = conj (FixedPuncture.connectorTransport T) (TorusHolonomy.holonomy
        ((MonodromyB.cuspTransport T).pull boundaryTorus) (1, negOne) firstAxis) := by
  unfold FixedPuncture.connectorTransport nodeFiber; rw [holonomy_first, holonomy_first, transport_eq]; exact (Gauge.homotopy (MonodromyB.cuspTransport T) toPuncture).eval (Path.Homotopic.Quotient.mk (circleLoop 1 1))

lemma left_gap : (FiberPath.punctures 0).InGap 2 (1-epsilon) :=
  gap2 _ (by norm_num [radiusB, epsilon]) (by norm_num [epsilon])

lemma right_gap : (FiberPath.punctures 0).InGap 3 (1+epsilon) := gap3 _ (by norm_num [epsilon])

lemma upperTransport_eq :
    upperTransport (MonodromyB.fiberTransport T) (circleY negOne) =
      toNodeTransport T 1*FixedPuncture.connectorTransport T :=
  (transportIn_trans (MonodromyB.fiberTransport T) ((FiberPath.punctures 0).gapPoint_mem_slitPlane
        true 0)
    ((FiberPath.punctures 0).mem_of_gap _ MonodromyB.right_gap) ((FiberPath.punctures 0).mem_of_gap true (show (FiberPath.punctures 0).InGap 2 (circleY negOne).val.re from isCircle_Y.base_neg ▸ FixedPuncture.left_gap))).symm

lemma pullback_eq :
    ((MonodromyB.cuspTransport T).pull boundaryTorus).pull (rightSlice (1 : Circle)) =
      (MonodromyB.fiberTransport T).pull circleY :=
  fiberB.pullback_eq T (f := boundaryTorus.comp (rightSlice _)) _

lemma commute_Y :
    Commute (baseHolonomy T) (RealPunctures.meridian (MonodromyB.fiberTransport T) 2) := by
  have e :=
    isCircle_Y.conjugate_holonomy (MonodromyB.fiberTransport T) FixedPuncture.left_gap
      FixedPuncture.right_gap
  rw [upperTransport_eq, ← pullback_eq T, ← (show TorusHolonomy.holonomy
        ((MonodromyB.cuspTransport T).pull boundaryTorus) (1, negOne) secondAxis =
        _ from holonomy_second ..)] at e
  rw [base_eq_right, FixedPuncture.fiber_conj, ←GroupTheory.ParitySubgroup.conj_comp_apply, show RealPunctures.meridian (MonodromyB.fiberTransport T) 2 = _ from e.symm]; exact (holonomy_commute ..).map _

variable {Z C' M : Type} [TopologicalSpace Z] [TopologicalSpace M] [TopologicalSpace C']
 {W : SmoothStructure Z 3} {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar
     Lattice.horizontal.collar Z} {D : S.Smooth W}
variable (F : Surgery.HandleAttachment D M C') (E : Transport M G)

lemma generators6 :
    ∃ z v, Generators6 (fiberP F E) (baseB F E)
      (((BoundaryTransport.boundaryTransport F E).pull MatchRelations.seam6)) z v := by
  let T := puncturedTransport F E; obtain ⟨p, hp⟩ := exists_loop_P T
  refine ⟨nodeBase, ?_⟩
  apply BoundaryTransport.generators6 F E (v := toNodeTransport T negOne) _ p hp
  change _ = baseHolonomy T; rw [base_eq_left, nodeFiber_eq_section6]

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyB.FixedPuncture
