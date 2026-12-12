import OAI.Geometry.ExoticSphere.MonodromyB

/-!
Circling C gives a full turn of the two inner punctures. The filling relation expresses the regular
fiber of region 7 as the inverse square of a meridian.
-/

/-! Reference point β negative real. Foot then to p negative. All indices zero-based. -/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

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
  BarHolonomy BarHolonomy.Cable
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)
open Lattice.CuspC hiding center_pos

abbrev fiberTransport := FiberPath.fiberTransport 1 T

abbrev cuspTransport := BoundaryTransport.cuspTransport T portsC

abbrev outerTransport := (MonodromyC.cuspTransport T).pull embed5

abbrev innerTransport := (MonodromyC.cuspTransport T).pull embed7

def punctureTorus : C(Manifold.TorusModel.Torus, region C) :=
  embed5.comp (TorusHolonomy.boundaryInclusion region5 (AttachingRegions.shearCharts height5) 0)

def nodeTorus : C(Manifold.TorusModel.Torus, region C) :=
  embed5.comp (TorusHolonomy.boundaryInclusion region5 (CircleProduct.parametrization 3) 2)

abbrev secondCircle (u : Circle) : OAI.Geometry.Manifold.TorusModel.Torus := (negOne, u)

lemma punctureTorus_apply (x : Manifold.TorusModel.Torus) :
    (punctureTorus x).val = (x.1, -1+epsilon • (x.2 : ℂ)) := by
  have e : (TorusMatrix.shear (height5 0)).act x=x := by erw [TorusMatrix.shear_act]; change (x.1*x.2 ^ (0:ℤ), x.2)=x; simp
  change includeOuter (collar _ 0 ((TorusMatrix.shear (height5 0)).act x) 0) = _
  rw [e]; apply Eq.trans (nodePants.fixed_collar ..); exact Prod.ext rfl (congrArg (-1+epsilon • ·) (thickness.outward_zero x.2))

lemma nodeTorus_apply (x : Manifold.TorusModel.Torus) :
    (MonodromyC.nodeTorus x).val = (x.1, 1+nodeRadius • (x.2 : ℂ)) :=
  (includeOuter_node x 0).trans (Prod.ext rfl (congrArg (1+nodeRadius • ·)
        (thickness.outward_zero ..)))

lemma nodeTorus_inner (x : Manifold.TorusModel.Torus) : MonodromyC.nodeTorus x=embed7 (TorusHolonomy.boundaryInclusion product7 (CircleProduct.parametrization 3) 2 (nodeMatrix.act x)) := Subtype.ext <| (includeOuter_node x 0).trans (by
  rw [show Band.pos (0 : Half) = Band.neg 0 from Band.neg_zero.symm]; exact (includeInner_node x 0).symm)

lemma puncture_base (u : Circle) : (punctureTorus (secondCircle u)).val.1 = negOne :=
  congrArg Prod.fst (punctureTorus_apply _)

lemma node_base (u : Circle) : (MonodromyC.nodeTorus (secondCircle u)).val.1 = negOne :=
  congrArg Prod.fst (nodeTorus_apply _)

def circleP := fiberC.toPlane (punctureTorus.comp (rightSlice negOne)) puncture_base

def nodeCircle := fiberC.toPlane (MonodromyC.nodeTorus.comp (rightSlice negOne)) node_base

@[simp] lemma inclusion_circleP (u : Circle) :
    cuspInclusion portsC (punctureTorus (secondCircle u)) = FiberPath.inclusion 1 (circleP u) :=
  (fiberC.inclusion_coord _ (puncture_base u)).symm

@[simp] lemma inclusion_nodeCircle (u : Circle) :
    cuspInclusion portsC (MonodromyC.nodeTorus (secondCircle u)) = FiberPath.inclusion 1
      (nodeCircle u) :=
  (fiberC.inclusion_coord _ (node_base u)).symm

lemma isCircle_P : IsCircle circleP (-1) epsilon := by
  constructor; · norm_num [epsilon]
  intro z; push_cast; exact congrArg Prod.snd (punctureTorus_apply (secondCircle z))

lemma isCircle_node : IsCircle nodeCircle 1 nodeRadius :=
  ⟨by norm_num [nodeRadius], fun z => by rw [Complex.ofReal_one]; exact congrArg Prod.snd (nodeTorus_apply (secondCircle z))⟩

abbrev ℘ := FiberPath.punctures 1

lemma pos0 : ℘.puncture 0 = -1 := by
  unfold ℘ FiberPath.punctures realPositions; dsimp only; rw [r0_stop]; norm_num

lemma pos1 : ℘.puncture 1 = 1-radiusC := by
  unfold ℘ FiberPath.punctures realPositions; dsimp only; rw [r1_stop]; rfl

lemma pos2 : ℘.puncture 2 = 1+radiusC := by
  unfold ℘ FiberPath.punctures realPositions; dsimp only; rw [r2_stop]; rfl

lemma gap0 (x : ℝ) (h : x < -1) : ℘.InGap 0 x := by
  intro j; rw [←pos0] at h; exact ⟨fun p => (not_lt_of_ge (Fin.zero_le _) p).elim, fun _ => h.trans_le (℘.puncture_strictMono.monotone (Fin.zero_le _))⟩

lemma gap1 (x : ℝ) (e : -1 < x) (l : x < 1-radiusC) : ℘.InGap 1 x := by
  intro j; constructor
  · intro h; obtain rfl : j = 0 := Fin.ext (show j.val = 0 from Nat.lt_one_iff.mp (show j.val < 1 from h)); rw [pos0]; exact e
  intro h; rw [←pos1] at l; exact l.trans_le (℘.puncture_strictMono.monotone (show 1 ≤ j from h))

lemma gap2 (x : ℝ) (e : 1-radiusC < x) (l : x < 1+radiusC) : ℘.InGap 2 x := by
  intro j; constructor
  · intro h; rw [←pos1] at e; exact lt_of_le_of_lt (℘.puncture_strictMono.monotone (show j ≤ 1 from Nat.le_of_lt_succ (show j.val < 2 from h))) e
  intro h; obtain rfl : j = 2 := Fin.ext (by have k : 2 ≤ j.val := h; change j.val = 2; omega); rw [pos2]; exact l

lemma gap3 (x : ℝ) (h : 1+radiusC < x) : ℘.InGap 3 x := by
  intro j; refine ⟨fun _ => ?_, fun k => ?_⟩
  · rw [←pos2] at h; exact lt_of_le_of_lt (℘.puncture_strictMono.monotone (show j ≤ 2 from Nat.le_of_lt_succ j.isLt)) h
  have p : 3 ≤ j.val := k; omega

lemma left_gap_P : ℘.InGap 0 (-1-epsilon) := gap0 _ (by norm_num [epsilon])

lemma right_gap_P : ℘.InGap 1 (-1+epsilon) :=
  gap1 _ (by norm_num [epsilon]) (by norm_num [epsilon, radiusC])

lemma left_gap_node : ℘.InGap 1 (1-nodeRadius) :=
  gap1 _ (by norm_num [nodeRadius]) (by norm_num [nodeRadius, radiusC])

lemma right_gap_node : ℘.InGap 3 (1+nodeRadius) := gap3 _ (by norm_num [nodeRadius, radiusC])

def baseHolonomy := Pants.meridian (T.pull WesternHolonomy.project.sectionMap) C negOne

def punctureHolonomy (x : Circle) :=
  TorusHolonomy.holonomy ((MonodromyC.cuspTransport T).pull punctureTorus) (secondCircle x)

abbrev toPTransport (u : Circle) := upperTransport (MonodromyC.fiberTransport T) (circleP u)

lemma pullback_puncture :
    ((MonodromyC.cuspTransport T).pull punctureTorus).pull (rightSlice negOne) =
      (MonodromyC.fiberTransport T).pull circleP :=
  fiberC.pullback_eq T (f := punctureTorus.comp (rightSlice negOne)) puncture_base

lemma pullback_node :
    ((MonodromyC.cuspTransport T).pull MonodromyC.nodeTorus).pull (rightSlice negOne) =
      (MonodromyC.fiberTransport T).pull nodeCircle :=
  fiberC.pullback_eq T (f := MonodromyC.nodeTorus.comp (rightSlice negOne)) node_base

lemma mem_cusp (v : Circle) (x : ℂ) (l : epsilon ≤ ‖x-(-1)‖) (k : ‖x‖ ≤ 16)
    (r : nodeRadius ≤ ‖x-1‖) :
    (v, x) ∈ region C :=
  (outer_range _).1
   ((nodePants.mem_range_iff (v, x)).2 (show (v, x) ∈ nodePants.region from ⟨l, k, r⟩)) |>.1

lemma first_segment_mem (v : Circle) (t : I) :
    (v, (↑(lerp (-8) (-1-epsilon) t) : ℂ)) ∈ region C := by
  let x := lerp (-8) (-1-epsilon) t; have a : -8 ≤ x := by unfold x lerp epsilon; linarith only [t.2.1]
  have b : x ≤ -1-epsilon := by unfold x lerp epsilon; linarith only [t.2.2];
  apply mem_cusp _ x
  · rw [←Complex.ofReal_one, ← Complex.ofReal_neg, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos] <;> unfold epsilon at * <;> linarith only [b]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; unfold epsilon at *; constructor <;> linarith only [a, b]
  rw [← Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos] <;> unfold epsilon at * <;> (try unfold nodeRadius) <;> linarith only [b]

lemma second_segment_mem (v : Circle) (t : I) :
    (v, (↑(lerp (-1+epsilon) (1-nodeRadius) t) : ℂ)) ∈ region C := by
  let x := lerp (-1+epsilon) (1-nodeRadius) t; have a : -1+epsilon ≤ x := by unfold x lerp epsilon nodeRadius; linarith only [t.2.1]
  have b : x ≤ 1-nodeRadius := by unfold x lerp epsilon nodeRadius; linarith only [t.2.2]
  apply mem_cusp _ x
  · rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg] <;> unfold epsilon at * <;> linarith only [a]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; unfold epsilon nodeRadius at *; constructor <;> linarith only [a, b]
  rw [← Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos] <;> unfold nodeRadius at * <;> linarith only [b]

def radialFamily : C(I × Circle, region C) := ⟨fun t => ⟨_, first_segment_mem t.2 t.1⟩, by fun_prop⟩

def sectionMap : C(Circle, region C) := radialFamily.comp (rightSlice (0 : I))

lemma sectionMap_apply (v : Circle) : (sectionMap v).val = (v, sectionPoint) :=
  Prod.ext rfl
    (by change (↑(lerp _ _ 0) : ℂ) = sectionPoint; rw [lerp_zero]; norm_num [sectionPoint])

lemma section_eq :
    (cuspInclusion portsC).comp sectionMap = WesternHolonomy.project.sectionMap.comp
      (leg pants C) := by
  apply ContinuousMap.ext; intro x; apply Subtype.ext; erw [cuspInclusion_apply, sectionMap_apply]; rfl

def toP : sectionMap.Homotopy (punctureTorus.comp (leftSlice negOne)) where
 toFun x := radialFamily x
 map_zero_left _ := rfl
 map_one_left x := by
   apply Subtype.ext; change (x, (↑(lerp _ _ 1) : ℂ)) = (punctureTorus _).val; rw [lerp_one, punctureTorus_apply]; simp; ring

def toNode :
    (punctureTorus.comp (leftSlice 1)).Homotopy (MonodromyC.nodeTorus.comp (leftSlice negOne)) where
 toFun t := ⟨_, second_segment_mem t.2 t.1⟩
 continuous_toFun:= by fun_prop
 map_zero_left x := by
   apply Subtype.ext; change (x, (↑(lerp _ _ 0) : ℂ)) = (punctureTorus _).val; rw [lerp_zero, punctureTorus_apply]; simp
 map_one_left x := by
   apply Subtype.ext; change (x, (↑(lerp _ _ 1) : ℂ)) = (MonodromyC.nodeTorus _).val; rw [lerp_one, nodeTorus_apply]; simp [coe_negOne]; ring

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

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
  BarHolonomy BarHolonomy.Cable
open Lattice.CuspC hiding center_pos
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

lemma transport_to_P :
    toPTransport T negOne = (MonodromyC.cuspTransport T).read (flow toP negOne) := by
  have k :
      FiberPath.inclusion 1 (FiberPath.punctures 1).basePoint = cuspInclusion portsC
        (sectionMap negOne) :=
    (inclusion_basePoint 1).trans
      ((congrArg WesternHolonomy.project.sectionMap connectingPath.target).trans (DFunLike.congr_fun section_eq.symm (negOne : Circle)))
  refine fiberC.walk_in_halfPlane T (p := sectionMap negOne) (q := punctureTorus
      (secondCircle negOne)) k (inclusion_circleP _).symm (c := ⟨flow toP negOne, flow_zero ..,
        flow_one ..⟩) (fun _ => rfl) (fun _ => show 0 ≤ sign true*0 by simp)

lemma base_eq_left :
    baseHolonomy T = conj (toPTransport T negOne) (punctureHolonomy T negOne firstAxis) := by
  unfold baseHolonomy punctureHolonomy Pants.meridian; rw [transport_to_P, pull_comp, ← section_eq, ←pull_comp]; rw [holonomy_first]
  exact (Gauge.homotopy (MonodromyC.cuspTransport T) toP).eval (Path.Homotopic.Quotient.mk
      (circleLoop 1 negOne))

lemma meridian_P :
    conj (toPTransport T negOne) (punctureHolonomy T negOne secondAxis) = RealPunctures.meridian
      (MonodromyC.fiberTransport T) 0 := by
  unfold punctureHolonomy; erw [holonomy_second, pullback_puncture T]; exact isCircle_P.conjugate_holonomy _ left_gap_P right_gap_P

lemma commute_P :
    Commute (baseHolonomy T) (RealPunctures.meridian (MonodromyC.fiberTransport T) 0) := by
  rw [base_eq_left, ←meridian_P]; exact (holonomy_commute ..).map _

lemma transport_upperArc :
    transportIn (MonodromyC.fiberTransport T) true (circleP 1) (circleP negOne) =
   (((MonodromyC.cuspTransport T).pull punctureTorus).pull (rightSlice negOne)).walk upperArc := by
  rw [pullback_puncture]; exact (transportIn_eq_walk _ (p := upperArc.map circleP.continuous) (fun t => isCircle_P.upper_mem _ (upperArc_im_nonneg t)))

lemma base_eq_right :
    baseHolonomy T = conj (toPTransport T 1) (punctureHolonomy T 1 firstAxis) := by
  let h := Path.Homotopic.Quotient.mk upperArc; let L := transportIn (MonodromyC.fiberTransport T) true (circleP 1) (circleP negOne)
  have k : punctureHolonomy T 1 firstAxis = conj L (punctureHolonomy T negOne firstAxis) := by
    dsimp only [punctureHolonomy]; rw [holonomy_rebase ((MonodromyC.cuspTransport T).pull punctureTorus) (secondCircle 1) (secondCircle negOne) (h.map (rightSlice negOne)), ←pull_eval]; unfold L; rw [transport_upperArc]; rfl
  have m : toPTransport T 1*L = toPTransport T negOne :=
    transportIn_trans (MonodromyC.fiberTransport T) ((FiberPath.punctures 1).gapPoint_mem_slitPlane
        true 0)
      ((FiberPath.punctures 1).mem_of_gap true (show _ from (show ℘.InGap 1 (circleP 1).val.re from isCircle_P.base_one ▸ right_gap_P)))
      ((FiberPath.punctures 1).mem_of_gap true (show ℘.InGap 0 (circleP negOne).val.re from isCircle_P.base_neg ▸ left_gap_P))
  rw [k, ←GroupTheory.ParitySubgroup.conj_comp_apply, m]; exact base_eq_left T

def nodeHolonomy (v : BarHolonomy.Slope) :=
  TorusHolonomy.holonomy ((MonodromyC.cuspTransport T).pull MonodromyC.nodeTorus)
    (secondCircle negOne) v

abbrev toNodeTransport := upperTransport (MonodromyC.fiberTransport T) (nodeCircle negOne)

lemma base_eq_node : baseHolonomy T = conj (toNodeTransport T) (nodeHolonomy T firstAxis) := by
  have e :
      punctureHolonomy T 1 firstAxis = conj ((MonodromyC.cuspTransport T).read (flow toNode negOne))
        (nodeHolonomy T firstAxis) := by
    unfold punctureHolonomy nodeHolonomy; rw [holonomy_first, holonomy_first]; exact (Gauge.homotopy (MonodromyC.cuspTransport T) toNode).eval (Path.Homotopic.Quotient.mk (circleLoop 1 negOne))
  have m :
      transportIn (MonodromyC.fiberTransport T) true (circleP 1) (nodeCircle negOne) =
        (MonodromyC.cuspTransport T).read (flow toNode negOne) :=
    fiberC.walk_in_halfPlane T (p := punctureTorus (secondCircle 1)) (q := MonodromyC.nodeTorus (secondCircle negOne)) (inclusion_circleP 1).symm (inclusion_nodeCircle _).symm (c := ⟨flow toNode negOne, toNode.map_zero_left _, toNode.map_one_left _⟩) (fun _ => rfl) (fun _ => show 0 ≤ sign true*0 by simp)
  have u : toPTransport T 1*(MonodromyC.cuspTransport T).read (flow toNode negOne) = toNodeTransport T := by rw [← m]; exact transportIn_trans _ (℘.gapPoint_mem_slitPlane true 0) (℘.mem_of_gap _ (show ℘.InGap 1 _ from isCircle_P.base_one ▸ right_gap_P)) (℘.mem_of_gap _ (show ℘.InGap 1 _ from isCircle_node.base_neg ▸ left_gap_node))
  rw [base_eq_right, e, ←GroupTheory.ParitySubgroup.conj_comp_apply, u]

lemma meridians_eq_node :
    RealPunctures.meridian (MonodromyC.fiberTransport T) 1 * RealPunctures.meridian
      (MonodromyC.fiberTransport T) 2 = conj (toNodeTransport T) (nodeHolonomy T secondAxis) := by
  change intervalHolonomy (MonodromyC.fiberTransport T) 1 2*intervalHolonomy (MonodromyC.fiberTransport T) 2 3 = _; rw [intervalHolonomy_trans, nodeHolonomy, holonomy_second];
  change _ = conj _ (circleHolonomy (((MonodromyC.cuspTransport T).pull MonodromyC.nodeTorus).pull
        (rightSlice negOne)) _ _)
  rw [pullback_node]; exact (isCircle_node.conjugate_holonomy (MonodromyC.fiberTransport T) left_gap_node right_gap_node).symm

def nodeBase := nodeMatrix.act (secondCircle negOne)

lemma product_eq_fiber :
    baseHolonomy T*(RealPunctures.meridian (MonodromyC.fiberTransport T) 1*RealPunctures.meridian
        (MonodromyC.fiberTransport T) 2) = conj (toNodeTransport T)
    (peripheral (innerTransport T) product7 (CircleProduct.parametrization 3) 2 nodeBase
        firstAxis) := by
  rw [base_eq_node, meridians_eq_node, ←map_mul (conj _)]
  unfold nodeHolonomy; rw [←holonomy_add, show firstAxis+secondAxis = ((1, 1) : BarHolonomy.Slope) from by decide]
  unfold peripheral; rw [← (show transform nodeMatrix (1, 1) = firstAxis from by decide), nodeBase, ←holonomy_transform, pull_comp, pull_comp]
  congr 1; apply holonomy_congr; apply (MonodromyC.cuspTransport T).pull_congr; exact nodeTorus_inner

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

/-! x and y simultaneously. Use before-cone coordinates. Prove generation for the particular two
leg choices (q,y) and basis paths, before filling the cone. -/

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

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
  BarHolonomy BarHolonomy.Cable
open Lattice.CuspC hiding center_pos
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

abbrev InnerPants := innerPants.complement

abbrev boundaryMap (i : Fin 3) := leg innerPants i

abbrev planeCoord := innerPants.planeCoord

abbrev InnerProduct := Space innerPants

abbrev baseQ := MonodromyC.boundaryMap 0 negOne

abbrev baseY := MonodromyC.boundaryMap 1 (1 : Circle)

lemma planeCoord_closedEmbedding : IsClosedEmbedding planeCoord :=
  innerPants.isClosedEmbedding_planeCoord CuspC.infinity_notMem

lemma planeCoord_Q (z) :
    planeCoord (MonodromyC.boundaryMap 0 z) = (radiusC : ℂ)+epsilon • (z : ℂ) :=
  isOpenEmbedding_ofComplex.injective (Eq.trans (innerPants.ofComplex_planeCoord
        CuspC.infinity_notMem _) (finite_chart ..))

lemma planeCoord_Y (z) :
    planeCoord (MonodromyC.boundaryMap 1 z) = ((-radiusC : ℝ) : ℂ)+epsilon • (z : ℂ) :=
  isOpenEmbedding_ofComplex.injective (Eq.trans (innerPants.ofComplex_planeCoord
        CuspC.infinity_notMem _) (finite_chart ..))

lemma planeCoord_node (z) :
    planeCoord (MonodromyC.boundaryMap 2 z) = nodeRadius • (↑(z⁻¹) : ℂ) := by
  have h : outerDisk.scale⁻¹=nodeRadius := by change ((2:ℝ))⁻¹=1/2; norm_num
  rw [←h]; exact isOpenEmbedding_ofComplex.injective (Eq.trans (innerPants.ofComplex_planeCoord CuspC.infinity_notMem _) (infinity_chart ..))

def innerPunctures : RealPunctures 2 where
 puncture := ![-radiusC, radiusC]
 gapCenter := ![-1, 0, 1]
 left_lt i := by fin_cases i <;> norm_num [radiusC]
 lt_right i := by fin_cases i <;> norm_num [radiusC]

abbrev innerPlane := innerPunctures.plane

lemma mem_innerPlane (x : ℂ) : ofComplex x ∈ Punctures.punctured innerPants ↔ x ∈ innerPlane := by
  have e₀ : (innerPants.chart 1).center = ofComplex ((-radiusC : ℝ) : ℂ) :=
    punctureDisk.center_affineChart _
  have e₁ : (innerPants.chart 0).center = ofComplex (radiusC : ℂ) :=
    punctureDisk.center_affineChart _
  have e₂ : (innerPants.chart 2).center = infty := outerDisk.center_infinityChart
  constructor
  · intro h i k; fin_cases i
    exact h ⟨(1 : Fin 3), e₀.trans (congrArg ofComplex k.symm)⟩; exact h ⟨(0 : Fin 3), e₁.trans (congrArg ofComplex k.symm)⟩
  rintro h ⟨i, k⟩; fin_cases i
  exact h 1 (isOpenEmbedding_ofComplex.injective (k.symm.trans e₁)); exact h 0 (isOpenEmbedding_ofComplex.injective (k.symm.trans e₀))
  exact ofComplex_ne_infty x (k.symm.trans e₂)

def planeInclusion : C(InnerPants, innerPlane) :=
  ⟨fun x => ⟨planeCoord x, (mem_innerPlane _).1
        ((innerPants.ofComplex_planeCoord CuspC.infinity_notMem x).symm ▸ Punctures.subset_punctured
          _ x.property)⟩, planeCoord_closedEmbedding.continuous.subtype_mk _⟩

def sphereInclusion : C(innerPlane, Punctures.punctured innerPants) :=
  ⟨fun x => ⟨ofComplex x.val, (mem_innerPlane _).2 x.property⟩,
      (isOpenEmbedding_ofComplex.continuous.comp continuous_subtype_val).subtype_mk _⟩

abbrev retract := (Punctures.retract innerPants).comp sphereInclusion

lemma retract_inclusion (x : InnerPants) :
    MonodromyC.retract (MonodromyC.planeInclusion x) = x := by
  change Punctures.retract innerPants _ = _; rw [show sphereInclusion (MonodromyC.planeInclusion x) = Punctures.inclusion innerPants x from Subtype.ext (innerPants.ofComplex_planeCoord CuspC.infinity_notMem x)]
  exact Punctures.retract_inclusion ..

abbrev innerCircleY := MonodromyC.planeInclusion.comp (MonodromyC.boundaryMap 1)

abbrev innerCircleQ := MonodromyC.planeInclusion.comp (MonodromyC.boundaryMap 0)

lemma innerCircleY_spec : IsCircle innerCircleY (-radiusC) epsilon :=
  ⟨by norm_num [epsilon], planeCoord_Y⟩

lemma innerCircleQ_spec : IsCircle innerCircleQ radiusC epsilon :=
  ⟨by norm_num [epsilon], planeCoord_Q⟩

lemma mem_innerPants (x : ℂ) :
    ofComplex x ∈ InnerPants ↔ epsilon ≤ ‖x-(radiusC : ℂ)‖ ∧ epsilon ≤ ‖x-((-radiusC : ℝ) : ℂ)‖ ∧
      ‖x‖ ≤ nodeRadius :=
  referenceRegion_iff (1, x)
-- Raw path from q left to y right.
def segmentCoord (t : I) := lerp (radiusC-epsilon) (-radiusC+epsilon) t

lemma segment_mem (t : I) : ofComplex (MonodromyC.segmentCoord t : ℂ) ∈ InnerPants := by
  let y := MonodromyC.segmentCoord t
  have A : y ≤ radiusC-epsilon := by dsimp only [y,MonodromyC.segmentCoord, lerp,radiusC,epsilon]; linarith only [t.2.1]
  have B : -radiusC+epsilon≤y := by dsimp only [y,MonodromyC.segmentCoord,lerp,radiusC,epsilon]; linarith only [t.2.2];
  apply (mem_innerPants _).2; change epsilon ≤ ‖↑y-(radiusC : ℂ)‖ ∧ epsilon ≤ ‖↑y-((-radiusC : ℝ) : ℂ)‖ ∧ ‖(y : ℂ)‖ ≤ nodeRadius
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real]; simp only [Real.norm_eq_abs, abs_le (a := y)]
  unfold radiusC nodeRadius epsilon at *; constructor
  · rw [abs_of_nonpos] <;> linarith only [A]
  · constructor
    · rw [abs_of_nonneg] <;> linarith only [B]
    constructor <;> linarith only [A, B]

def connectingPath : Path baseQ baseY := by
  let f : C(I, InnerPants) := ⟨fun t => ⟨ofComplex (MonodromyC.segmentCoord t : ℂ), MonodromyC.segment_mem t⟩, (isOpenEmbedding_ofComplex.continuous.comp (show Continuous (fun t : I => (MonodromyC.segmentCoord t : ℂ)) from by unfold MonodromyC.segmentCoord; fun_prop)).subtype_mk _⟩
  have k (t : I) : planeCoord (f t) = (MonodromyC.segmentCoord t : ℂ) :=
    RiemannSphere.affineCoord_ofComplex _
  refine ⟨f, planeCoord_closedEmbedding.injective ?_, planeCoord_closedEmbedding.injective ?_⟩
  · change planeCoord (f 0) = planeCoord (MonodromyC.boundaryMap 0 _); rw [planeCoord_Q, k, MonodromyC.segmentCoord, lerp_zero, coe_negOne]; simp; ring
  change planeCoord (f 1) = planeCoord (MonodromyC.boundaryMap 1 _); rw [planeCoord_Y, k, MonodromyC.segmentCoord, lerp_one]; simp

lemma connectingPath_coord (t : I) :
    (MonodromyC.planeInclusion (MonodromyC.connectingPath t) : ℂ) =
      (MonodromyC.segmentCoord t : ℂ) :=
  RiemannSphere.affineCoord_ofComplex _

lemma inner_left_Y : innerPunctures.InGap 0 (-radiusC-epsilon) := by
  intro j; fin_cases j <;> norm_num [innerPunctures, radiusC, epsilon, Fin.lt_def]

lemma inner_right_Y : innerPunctures.InGap 1 (-radiusC+epsilon) := by
  intro j; fin_cases j <;> norm_num [innerPunctures, radiusC, epsilon, Fin.lt_def]

lemma inner_left_Q : innerPunctures.InGap 1 (radiusC-epsilon) := by
  intro j; fin_cases j <;> norm_num [innerPunctures, radiusC, epsilon, Fin.lt_def]

lemma inner_right_Q : innerPunctures.InGap 2 (radiusC+epsilon) := by
  intro j; fin_cases j <;> norm_num [innerPunctures, radiusC, epsilon, Fin.lt_def]

variable (U : Transport InnerPants G)

abbrev innerHolonomyY := circleHolonomy (U.pull (MonodromyC.boundaryMap 1)) 1 1

abbrev innerHolonomyQ := circleHolonomy (U.pull (MonodromyC.boundaryMap 0)) negOne 1

lemma generated_in_pants (K : Subgroup G) (a : innerHolonomyY U ∈ K)
    (b : conj (U.walk MonodromyC.connectingPath)⁻¹ (innerHolonomyQ U) ∈ K) :
    U.HolonomyLE baseY K := by
  let F := U.pull MonodromyC.retract
  have e : F.pull MonodromyC.planeInclusion = U :=
    U.pull_congr (MonodromyC.retract.comp MonodromyC.planeInclusion) (.id _) retract_inclusion
  have nQ : MonodromyC.planeInclusion baseQ ∈ innerPunctures.slitPlane true :=
    innerPunctures.mem_of_gap _ (show innerPunctures.InGap 1 _ from innerCircleQ_spec.base_neg ▸
        inner_left_Q)
  have nY : MonodromyC.planeInclusion baseY ∈ innerPunctures.slitPlane true :=
    innerPunctures.mem_of_gap _ (show innerPunctures.InGap 1 _ from innerCircleY_spec.base_one ▸
        inner_right_Y)
  have g := holonomy_at_left F innerCircleQ_spec inner_left_Q inner_right_Q; change conj (transportIn F true (MonodromyC.planeInclusion baseQ) innerPunctures.basePoint) (RealPunctures.meridian F 1) = circleHolonomy ((F.pull MonodromyC.planeInclusion).pull (MonodromyC.boundaryMap 0)) negOne 1 at g
  have k := holonomy_at_right F innerCircleY_spec inner_left_Y inner_right_Y; change conj (transportIn F true (MonodromyC.planeInclusion baseY) innerPunctures.basePoint) (RealPunctures.meridian F 0) = circleHolonomy ((F.pull MonodromyC.planeInclusion).pull (MonodromyC.boundaryMap 1)) 1 1 at k
  rw [e] at g k
  have r : transportIn F true (MonodromyC.planeInclusion baseQ) (MonodromyC.planeInclusion baseY) = U.walk connectingPath := Eq.trans (transportIn_eq_walk F (p := MonodromyC.connectingPath.map MonodromyC.planeInclusion.continuous) (fun t => innerPunctures.mem_of_halfPlane true (x := MonodromyC.planeInclusion (MonodromyC.connectingPath t)) (by rw [connectingPath_coord]; simp))) (congrArg (fun v => v.walk MonodromyC.connectingPath) e)
  have u :
      transportIn F true (MonodromyC.planeInclusion baseY) innerPunctures.basePoint =
        (U.walk MonodromyC.connectingPath)⁻¹ * transportIn F true (MonodromyC.planeInclusion baseQ)
        innerPunctures.basePoint :=
    eq_inv_mul_of_mul_eq (r ▸ transportIn_trans F nQ nY (innerPunctures.gapPoint_mem_slitPlane true
          0))
  have z : F.HolonomyLE (MonodromyC.planeInclusion baseY) K := by
    apply generated_at F nY K; intro i; fin_cases i
    · erw [k]; exact a
    erw [u, GroupTheory.ParitySubgroup.conj_comp_apply, g]; exact b
  exact e ▸ z.pull MonodromyC.planeInclusion baseY

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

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
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations Generators BoundaryTransport
  BarHolonomy BarHolonomy.Cable
open Lattice.CuspC hiding center_pos
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

abbrev includePants : C(InnerPants, InnerProduct) := rightSlice negOne

abbrev halfTurn (x : Circle) := MonodromyB.halfTurn x

lemma includePants_apply (x : InnerPants) :
    (embed7 (includePants x)).val = (negOne, 1-planeCoord x) := by
  refine Prod.ext rfl ?_; change 1+rotate negOne (planeCoord x) = _; simp [rotate, coe_negOne]; ring

lemma base_angle (x : InnerPants) : (embed7 (includePants x)).val.1 = negOne := rfl

def reflectPants := fiberC.toPlane (embed7.comp includePants) base_angle

lemma reflectPants_apply (x : InnerPants) : (reflectPants x : ℂ) = 1-planeCoord x :=
  congrArg Prod.snd (includePants_apply x)

lemma pullback_pants :
    (MonodromyC.fiberTransport T).pull reflectPants = (innerTransport T).pull includePants :=
  (fiberC.pullback_eq T (f := embed7.comp includePants) base_angle).symm

def q℘ := reflectPants.comp ((MonodromyC.boundaryMap 0).comp MonodromyB.halfTurn)

def y℘ := reflectPants.comp ((MonodromyC.boundaryMap 1).comp MonodromyB.halfTurn)

lemma isCircle_Q : IsCircle q℘ (1-radiusC) epsilon := by
  constructor; · norm_num [epsilon]
  intro z; change (reflectPants (MonodromyC.boundaryMap 0 (halfTurn z)) : ℂ) = _; rw [reflectPants_apply, planeCoord_Q]; unfold halfTurn; change 1-(_+ epsilon • ((↑(negOne*z)) : ℂ)) = _; push_cast; rw [coe_negOne]; simp; ring

lemma isCircle_Y : IsCircle y℘ (1+radiusC) epsilon := by
  constructor; · norm_num [epsilon]
  intro z; change (reflectPants (MonodromyC.boundaryMap 1 (halfTurn z)) : ℂ) = _; rw [reflectPants_apply, planeCoord_Y]; change 1-(_+epsilon • ((↑(negOne*z)) : ℂ)) = _; push_cast; rw [coe_negOne]; simp; ring

lemma holonomy_halfTurn (V : Transport Circle G) (z : Circle) :
    circleHolonomy (V.pull MonodromyB.halfTurn) z 1 = circleHolonomy V (halfTurn z) 1 :=
  TorusHolonomy.walk_eq
 (p := (circleLoop 1 z).map MonodromyB.halfTurn.continuous) (q := circleLoop 1 _) V (fun t => by change negOne*circleLoop 1 z t = _; rw [circleLoop_one, circleLoop_one, ← mul_assoc]; rfl)

lemma circleQ_one : q℘ 1 = reflectPants baseQ :=
  congrArg (fun v => reflectPants (MonodromyC.boundaryMap 0 v)) MonodromyB.halfTurn_one

lemma circleY_negOne : y℘ negOne = reflectPants baseY :=
  congrArg (fun v => reflectPants (MonodromyC.boundaryMap 1 v)) MonodromyB.halfTurn_negOne

abbrev holonomyQ := innerHolonomyQ ((innerTransport T).pull includePants)

abbrev holonomyY := innerHolonomyY ((innerTransport T).pull includePants)

abbrev upperTransport (t : InnerPants) :=
  RealPunctures.upperTransport (MonodromyC.fiberTransport T) (reflectPants t)

lemma left_gap_Q : ℘.InGap 1 (1-radiusC-epsilon) :=
  gap1 _ (by norm_num [radiusC, epsilon]) (by norm_num [radiusC, epsilon])

lemma right_gap_Q : ℘.InGap 2 (1-radiusC+epsilon) :=
  gap2 _ (by norm_num [radiusC, epsilon]) (by norm_num [radiusC, epsilon])

lemma left_gap_Y : ℘.InGap 2 (1+radiusC-epsilon) :=
  gap2 _ (by norm_num [radiusC, epsilon]) (by norm_num [radiusC, epsilon])

lemma right_gap_Y : ℘.InGap 3 (1+radiusC+epsilon) := gap3 _ (by norm_num [radiusC, epsilon])

lemma baseQ_mem : reflectPants baseQ∈℘.slitPlane true :=
  circleQ_one ▸ ℘.mem_of_gap _ (x := q℘ 1) (show ℘.InGap 2 _ from isCircle_Q.base_one ▸ right_gap_Q)

lemma baseY_mem : reflectPants baseY∈℘.slitPlane true :=
  circleY_negOne ▸ ℘.mem_of_gap _ (x := y℘ negOne) (show ℘.InGap 2 _ from isCircle_Y.base_neg ▸
      left_gap_Y)

lemma holonomyQ_eq : circleHolonomy ((MonodromyC.fiberTransport T).pull q℘) 1 1 = holonomyQ T := by
  change circleHolonomy ((((MonodromyC.fiberTransport T).pull reflectPants).pull (MonodromyC.boundaryMap 0)).pull MonodromyB.halfTurn) 1 1 = _; rw [pullback_pants, holonomy_halfTurn]; erw [show halfTurn 1 = negOne from MonodromyB.halfTurn_one]

lemma holonomyY_eq :
    circleHolonomy ((MonodromyC.fiberTransport T).pull y℘) negOne 1 = holonomyY T := by
  change circleHolonomy ((((MonodromyC.fiberTransport T).pull reflectPants).pull (MonodromyC.boundaryMap 1)).pull MonodromyB.halfTurn) negOne 1 = _; rw [pullback_pants, holonomy_halfTurn]; erw [show halfTurn negOne = 1 from MonodromyB.halfTurn_negOne]

lemma meridian_Q :
    conj (MonodromyC.upperTransport T baseQ) (holonomyQ T) = RealPunctures.meridian
      (MonodromyC.fiberTransport T) 1 := by
  rw [← holonomyQ_eq, ← PunctureHolonomy.RealPunctures.holonomy_at_right (MonodromyC.fiberTransport T) isCircle_Q left_gap_Q right_gap_Q, circleQ_one, transportIn_symm _ baseQ_mem (℘.gapPoint_mem_slitPlane true 0)]; change conj (MonodromyC.upperTransport T baseQ) (conj (MonodromyC.upperTransport T baseQ)⁻¹ _) = _; exact GroupTheory.ParitySubgroup.conj_self_inv_cancel ..

lemma meridian_Y :
    conj (MonodromyC.upperTransport T baseY) (holonomyY T) = RealPunctures.meridian
      (MonodromyC.fiberTransport T) 2 := by
  have h := isCircle_Y.conjugate_holonomy (MonodromyC.fiberTransport T) left_gap_Y right_gap_Y; rw [holonomyY_eq, circleY_negOne] at h; exact h

def nodeLeft := MonodromyC.boundaryMap 2 (1 : Circle)

abbrev punctureLeft := MonodromyC.boundaryMap 0 (1 : Circle)

lemma nodeLeft_eq : reflectPants nodeLeft = nodeCircle negOne := Subtype.ext (by
  rw [reflectPants_apply, isCircle_node.base_neg, nodeLeft, planeCoord_node]; simp)

lemma nodeBase_eq : nodeBase = secondCircle 1 := by
  change nodeMatrix.act _ = _; simp [TorusMatrix.act, CuspC.nodeMatrix, secondCircle]

def radialCoord (t : I) := lerp nodeRadius (radiusC+epsilon) t

lemma radial_mem (t : I) : ofComplex (radialCoord t : ℂ) ∈ InnerPants := by
  let x := radialCoord t; have k : x≤nodeRadius:= by dsimp only [x,radialCoord,lerp,nodeRadius,radiusC,epsilon]; linarith only [t.2.1]
  have u : radiusC+epsilon≤x := by dsimp only [x,radialCoord,lerp,nodeRadius,radiusC,epsilon]; linarith only [t.2.2]
  apply mem_innerPants (x : ℂ) |>.2
  rw [← Complex.ofReal_sub, ←Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Complex.norm_real]
  simp only [Real.norm_eq_abs]; unfold nodeRadius radiusC epsilon at *; constructor
  · rw [abs_of_nonneg] <;> linarith only [u]
  constructor; · rw [abs_of_nonneg] <;> linarith only [u]
  rw [abs_of_nonneg]; exact k; linarith only [u]

def toPuncture : Path nodeLeft punctureLeft := by
  let f : C(I, InnerPants) := ⟨fun t => ⟨ofComplex (radialCoord t : ℂ), radial_mem t⟩, (isOpenEmbedding_ofComplex.continuous.comp (show Continuous (fun t : I => (radialCoord t : ℂ)) from by unfold radialCoord; fun_prop)).subtype_mk _⟩
  have h (t : I) : planeCoord (f t) = (radialCoord t : ℂ) := RiemannSphere.affineCoord_ofComplex _
  refine ⟨f, planeCoord_closedEmbedding.injective ?_, planeCoord_closedEmbedding.injective ?_⟩
  · change planeCoord (f 0) = planeCoord (MonodromyC.boundaryMap 2 _); rw [h, planeCoord_node, radialCoord, lerp_zero]; simp
  change planeCoord (f 1) = planeCoord (MonodromyC.boundaryMap 0 _); rw [h, radialCoord, lerp_one, planeCoord_Q]; push_cast; simp

def upperCrossing : Path punctureLeft baseQ :=
  ((upperArc.map ((MonodromyC.boundaryMap 0).comp MonodromyB.halfTurn).continuous).symm).cast
    (congrArg (MonodromyC.boundaryMap 0) MonodromyB.halfTurn_negOne.symm)
    (congrArg (MonodromyC.boundaryMap 0) MonodromyB.halfTurn_one.symm)

lemma crossing_image (x : I) : reflectPants (upperCrossing x) = q℘ (upperArc.symm x) := rfl

abbrev pantsTransport := (innerTransport T).pull includePants

lemma walk_upper (r q : InnerPants) (c : Path r q) (h : ∀ t, 0 ≤ (reflectPants (c t)).val.im) :
    transportIn (MonodromyC.fiberTransport T) true (reflectPants r) (reflectPants q) =
      (pantsTransport T).walk c := (RealPunctures.transportIn_eq_walk _
        (p := c.map reflectPants.continuous) (fun t => (FiberPath.punctures 1).mem_of_halfPlane true
          (x := reflectPants (c t)) (by simpa [sign] using h t))).trans
      (congrArg (fun U => U.walk c) (pullback_pants T))

lemma walk_toPuncture :
    transportIn (MonodromyC.fiberTransport T) true (reflectPants nodeLeft)
      (reflectPants punctureLeft) = (pantsTransport T).walk toPuncture := by
  apply walk_upper; intro t; rw [reflectPants_apply, show planeCoord (toPuncture t) = (radialCoord t : ℂ) from RiemannSphere.affineCoord_ofComplex _]; simp

lemma walk_crossing :
    transportIn (MonodromyC.fiberTransport T) true (reflectPants punctureLeft)
      (reflectPants baseQ) = (pantsTransport T).walk upperCrossing := by
  apply walk_upper; intro t; rw [crossing_image, isCircle_Q.parametrize];
  have u : 0 ≤ epsilon := by norm_num [epsilon]
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]; exact mul_nonneg u (upperArc_im_nonneg (unitInterval.symm t))

lemma walk_connectingPath :
    transportIn (MonodromyC.fiberTransport T) true (reflectPants baseQ) (reflectPants baseY) =
      (pantsTransport T).walk connectingPath := by
  apply walk_upper; intro t; rw [reflectPants_apply, (show planeCoord (MonodromyC.connectingPath t) = (MonodromyC.segmentCoord t : ℂ) from connectingPath_coord _)]; simp

lemma transport_to_node : MonodromyC.upperTransport T nodeLeft = toNodeTransport T := by
  unfold MonodromyC.upperTransport; rw [nodeLeft_eq]

def toBaseQ : PathClass nodeLeft baseQ :=
  Path.Homotopic.Quotient.mk (toPuncture.trans upperCrossing)

lemma transport_to_Q :
    toNodeTransport T*(pantsTransport T).eval toBaseQ = MonodromyC.upperTransport T baseQ := by
  rw [← transport_to_node, toBaseQ, mk_trans, eval_trans]
  change MonodromyC.upperTransport T nodeLeft*((pantsTransport T).walk
      toPuncture*(pantsTransport T).walk upperCrossing) = _
  have k : reflectPants nodeLeft ∈ ℘.slitPlane true :=
    nodeLeft_eq.symm ▸ ℘.mem_of_gap true (show ℘.InGap 1 _ from isCircle_node.base_neg ▸
        left_gap_node)
  have j : reflectPants punctureLeft ∈ ℘.slitPlane true := by
    have e : q℘ negOne = reflectPants punctureLeft :=
      congrArg (fun v => reflectPants (MonodromyC.boundaryMap 0 v)) MonodromyB.halfTurn_negOne
    exact e ▸ ℘.mem_of_gap true (show ℘.InGap 1 _ from isCircle_Q.base_neg ▸ left_gap_Q)
  rw [← walk_toPuncture, ←walk_crossing, RealPunctures.transportIn_trans _ k j baseQ_mem]; exact transportIn_trans _ (℘.gapPoint_mem_slitPlane true 0) k baseQ_mem

lemma transport_to_Y :
    MonodromyC.upperTransport T baseQ*(pantsTransport T).walk MonodromyC.connectingPath =
      MonodromyC.upperTransport T baseY := by
  rw [←walk_connectingPath]; exact transportIn_trans _ (℘.gapPoint_mem_slitPlane true 0) baseQ_mem baseY_mem

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

namespace OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC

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
open TorusHolonomy hiding Slope torusLoop fiber_loop_conj
open MulAut (conj)
open SeamRelations PeripheralRelations BarHolonomy.MatchRelations Generators BoundaryTransport
  BarHolonomy BarHolonomy.Cable
open Lattice.CuspC hiding center_pos
noncomputable section
set_option synthInstance.maxSize 8192
variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (T : Transport puncturedBundle G)

def fiberAt (i : Fin 3) (x : Circle) :=
  peripheral (innerTransport T) product7 (CircleProduct.parametrization 3) i
    (secondCircle x) firstAxis

def fiber7 := conj (MonodromyC.upperTransport T baseQ) (fiberAt T 0 negOne)

lemma fiber_rebase (i j : Fin 3) {x y : Circle} (p : PathClass (MonodromyC.boundaryMap i x)
      (MonodromyC.boundaryMap j y)) :
    fiberAt T i x = conj ((pantsTransport T).eval p) (fiberAt T j y) := by
  have k := TorusHolonomy.fiber_loop_conj (innerTransport T) 1 (p := p.map includePants)
  unfold fiberAt; dsimp only [firstAxis, product7]; rw [fiber_peripheral, fiber_peripheral]; unfold pantsTransport; rw [pull_eval]; exact k

lemma node_product :
    baseHolonomy T*(RealPunctures.meridian (MonodromyC.fiberTransport T) 1*RealPunctures.meridian
        (MonodromyC.fiberTransport T) 2) = fiber7 T := by
  rw [product_eq_fiber, nodeBase_eq]; change conj _ (fiberAt T 2 1) = _; erw [fiber_rebase (p := toBaseQ) T 2 0, ← GroupTheory.ParitySubgroup.conj_comp_apply, transport_to_Q]; rfl

lemma fiber7_at_Y : fiber7 T = conj (MonodromyC.upperTransport T baseY) (fiberAt T 1 1) := by
  unfold fiber7; rw [fiber_rebase T 0 1 (Path.Homotopic.Quotient.mk MonodromyC.connectingPath), ← GroupTheory.ParitySubgroup.conj_comp_apply]; change conj (MonodromyC.upperTransport T baseQ * (pantsTransport T).walk MonodromyC.connectingPath) _ = _; rw [transport_to_Y]

lemma section_eq_holonomy (x : Circle) (i : Fin 3) :
    peripheral (innerTransport T) product7 (CircleProduct.parametrization 3) i
      (secondCircle x) secondAxis = circleHolonomy ((pantsTransport T).pull
        (MonodromyC.boundaryMap i)) x 1 := by
  unfold peripheral; rw [holonomy_second]; rfl

lemma commute_Y : Commute (fiber7 T) (RealPunctures.meridian (MonodromyC.fiberTransport T) 2) := by
  rw [fiber7_at_Y, ← meridian_Y, show holonomyY T = _ from (section_eq_holonomy T 1 1).symm]; exact (holonomy_commute ..).map _

variable {Z M Y K : Type} [TopologicalSpace Y] {W : SmoothStructure Y 3}
  {S : Manifold.Gluing.CollarGluing Lattice.vertical.collar Lattice.horizontal.collar Y}
 {D : S.Smooth W} [TopologicalSpace M] [TopologicalSpace Z] (F : Surgery.HandleAttachment D M Z)
   (U : Transport M G)

lemma fiber7_eq_inv_sq (T : Transport puncturedBundle G) (H : T = puncturedTransport F U) :
    fiber7 T = (RealPunctures.meridian (MonodromyC.fiberTransport T) 1 ^ 2)⁻¹ := by
  have h := BoundaryTransport.cone7_trivial_on_cusp F U (secondCircle negOne); rw [← H] at h
  have k : fiberAt T 0 negOne = (holonomyQ T ^ 2)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, show holonomyQ T = _ from (section_eq_holonomy T negOne 0).symm]
    unfold fiberAt peripheral; rw [← holonomy_nsmul, ← holonomy_add, show firstAxis +(2 : ℕ) • secondAxis = ((1, 2) : BarHolonomy.Slope) from by decide]; exact h
  rw [fiber7, k, ←meridian_Q, map_inv, map_pow]

lemma generated_by_Q_Y (h : fiber7 T = (RealPunctures.meridian (MonodromyC.fiberTransport T) 1 ^
        2)⁻¹) (g : G) (k : PathClass (includePants baseY) (includePants baseY)) :
    conj (g*MonodromyC.upperTransport T baseY) ((innerTransport T).eval k) ∈
      Subgroup.closure {conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 1),
        conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 2)} := by
  let K :=
    Subgroup.closure ({conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 1),
          conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 2)} : Set G)
  let S := K.comap (conj (g*MonodromyC.upperTransport T baseY)).toMonoidHom
  have q : conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 1) ∈ K :=
    Subgroup.subset_closure (by simp)
  have y : conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 2) ∈ K :=
    Subgroup.subset_closure (by simp)
  change (innerTransport T).eval k ∈ S
  have depth : (pantsTransport T).HolonomyLE baseY S := by
    apply generated_in_pants (pantsTransport T)
    · change conj _ (holonomyY T) ∈ K; rw [GroupTheory.ParitySubgroup.conj_comp_apply, meridian_Y]; exact y
    change conj _ (conj ( (pantsTransport T).walk MonodromyC.connectingPath )⁻¹ (holonomyQ T)) ∈ K
    rw [GroupTheory.ParitySubgroup.conj_comp_apply, ← GroupTheory.ParitySubgroup.conj_comp_apply
        (a := MonodromyC.upperTransport T baseY)]
    rw [← transport_to_Y, mul_inv_cancel_right, meridian_Q]; exact q
  have r : ((innerTransport T).pull (leftSlice baseY)).HolonomyLE negOne S := by
    apply generated_by_circleHolonomy; change conj _ (circleHolonomy _ _ _) ∈ K
    have e : circleHolonomy ((innerTransport T).pull (leftSlice baseY)) negOne 1 = fiberAt T 1 1 :=
      (fiber_peripheral 3 innerPants (i := 1) _ 1 (secondCircle 1)).symm
    rw [e, GroupTheory.ParitySubgroup.conj_comp_apply, ← fiber7_at_Y, h, map_inv, map_pow]; exact K.inv_mem (K.pow_mem q 2)
  exact (holonomy_le_of_factors (innerTransport T) S r depth).mem k

lemma raw_at_leg :
    (TorusHolonomy.boundaryInclusion product7 (AttachingRegions.shearCharts height7) 1) =
      (TorusHolonomy.boundaryInclusion product7 (CircleProduct.parametrization 3) 1) := by
  apply ContinuousMap.ext; intro x; change TorusHolonomy.boundaryInclusion product7 (CircleProduct.parametrization 3) 1 ((TorusMatrix.shear (height7 1)).act x) = _
  rw [show TorusMatrix.shear (height7 1) = 1 from by decide, TorusMatrix.one_act]

lemma generators7 :
    ∃ z v, Generators7 (((fiberQ F U)^2)⁻¹) (fiberQ F U) (fiberY F U)
      ((BoundaryTransport.boundaryTransport F U).pull MatchRelations.seam7) z v := by
  let T := puncturedTransport F U; let g := basePathTransport T; let K := Subgroup.closure ({fiberQ F U, fiberY F U} : Set G); let s := secondCircle 1
  have h := fiber7_eq_inv_sq F U T rfl
  have y : fiberY F U = conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 2) :=
    meridian_conj T 2
  have q : fiberQ F U = conj g (RealPunctures.meridian (MonodromyC.fiberTransport T) 1) :=
    meridian_conj T 1
  have m : peripheral (innerTransport T) product7 (AttachingRegions.shearCharts height7) 1 s firstAxis = fiberAt T 1 1 := by unfold peripheral fiberAt; rw [raw_at_leg]; rfl
  refine ⟨s, BoundaryTransport.generators7 F U (x := s) (v := g*MonodromyC.upperTransport T baseY)
      ?_ ?_ ?_⟩
  · change conj _ (peripheral (innerTransport T) _ _ _ _ firstAxis) = _; rw [m, GroupTheory.ParitySubgroup.conj_comp_apply, ← fiber7_at_Y, h, q, map_inv, map_pow]
  · have e :
        peripheral (innerTransport T) product7 (AttachingRegions.shearCharts height7) 1 s
          secondAxis = holonomyY T := by
      unfold peripheral; rw [raw_at_leg]; exact section_eq_holonomy T 1 1
    change conj _ (peripheral (innerTransport T) _ _ _ _ secondAxis) = _; rw [e, GroupTheory.ParitySubgroup.conj_comp_apply, meridian_Y, y]
  obtain e : freePort7 s = includePants baseY := congrArg (fun t => t s) raw_at_leg
  intro p; erw [show _ = _ from q, y]; exact eval_cast (innerTransport T) p e.symm e.symm ▸ generated_by_Q_Y T h g _

end

end OAI.Geometry.ExoticSphere.WesternHolonomy.MonodromyC
