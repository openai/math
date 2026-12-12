import Mathlib.Topology.Separation.Lemmas
import OAI.Geometry.DiskEmbedding.TowerLimit

/-!
Start the tower with the standard annular collar. Relative shrinking moves the inner bidisk
into an admissible open set while fixing a band of the collar.
-/

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
  OAI.Topology.InvarianceOfDomain.OnePointInversion
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

abbrev outerRadius : ℝ := 3/4

abbrev innerRadius : ℝ := 5/8

namespace InitialCollar

def innerBidisk := Bidisk.closed 1 innerRadius

def exterior := (Bidisk.openSet 3 outerRadius)ᶜ

def annularBand (a b c : ℝ) :=
  point '' ((closedBall (0 : Topology.Cell.Plane) b \ ball 0 a) ×ˢ closedBall
      (0 : Topology.Cell.Plane) c)

def attachingCollar := annularBand 1 3 outerRadius

abbrev attachingMap (v : Topology.Cell.SquareCircle × Topology.Cell.Disk) : ModelSphere :=
  point (circleVec v.1, v.2.val)

@[simp] theorem mem_band (x : ProductPlane) (a b c) :
    point x ∈ annularBand a b c ↔ (‖x.1‖ ≤ b ∧ a ≤ ‖x.1‖) ∧ ‖x.2‖ ≤ c := by
  simp [annularBand]

lemma band_mono {a b c A B C} (t : A ≤ a) (m : b ≤ B) (v : c ≤ C) :
    annularBand a b c ⊆ annularBand A B C := by
  refine image_mono (prod_mono (sdiff_subset_sdiff (closedBall_subset_closedBall m)
        (ball_subset_ball t))
    (closedBall_subset_closedBall v))

lemma compact_band (a b c) : IsCompact (annularBand a b c) :=
  (((isCompact_closedBall ..).inter_right isOpen_ball.isClosed_compl).prod
      (isCompact_closedBall ..)).image OnePoint.continuous_coe

lemma connected_collar : IsConnected attachingCollar := by
  refine IsConnected.image ?_ point OnePoint.continuous_coe.continuousOn
  refine IsConnected.prod ?_ ((convex_closedBall (0 : Topology.Cell.Plane) outerRadius).isConnected
      ⟨0, mem_closedBall_self (by norm_num [outerRadius])⟩)
  have h :
      closedBall (0 : Topology.Cell.Plane) 3 \ ball 0 1 = logPolar ''
        ((univ : Set Topology.Cell.SquareCircle) ×ˢ Icc 0 (Real.log 3)) := by
    ext x; constructor
    · rintro ⟨k, b⟩
      have d : x ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (le_of_not_gt (mt mem_ball_zero_iff.mpr b)))
      obtain ⟨u, rfl⟩ := subset_of_eq range_logPolar.symm d
      refine mem_image_of_mem _ (show u ∈ _ from ⟨mem_univ _, ?_⟩); rw [mem_closedBall_zero_iff, norm_logPolar] at k; rw [mem_ball_zero_iff, norm_logPolar] at b
      exact ⟨Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact le_of_not_gt b),
       Real.exp_le_exp.mp (by rw [Real.exp_log (by norm_num)]; exact k)⟩
    rintro ⟨u, k, rfl⟩; refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_logPolar]; exact le_trans (Real.exp_le_exp.mpr k.2.2) (Real.exp_log (by norm_num : (0 : ℝ) < 3)).le
    rw [mem_ball_zero_iff, norm_logPolar]; exact not_lt.mpr (Real.exp_zero ▸ Real.exp_le_exp.mpr k.2.1)
  rw [h]; refine (isConnected_univ.prod (isConnected_Icc (Real.log_nonneg ?_))).image _ logPolar_openEmbedding.continuous.continuousOn; norm_num

lemma disjoint : Disjoint innerBidisk exterior := by
  apply disjoint_compl_right_iff_subset.mpr; exact image_mono (prod_mono (closedBall_subset_ball (by norm_num))
    (closedBall_subset_ball (by norm_num [innerRadius,outerRadius])))

def initialInterval : HeightInterval :=
  ⟨Real.log innerRadius, Real.log outerRadius, (Real.log_lt_log_iff (by norm_num [innerRadius])
        (by norm_num [outerRadius])).mpr
  (by norm_num [innerRadius,outerRadius])⟩

def expParam : RadiusParam initialInterval where
 r := Real.exp
 cont := Real.continuous_exp.continuousOn
 strictMonoOn := Real.exp_strictMono.strictMonoOn _
 pos := Real.exp_pos _
 bound := by change Real.exp (Real.log outerRadius) < _; rw [Real.exp_log]; all_goals norm_num [outerRadius]

lemma exp_range (x : ℝ) :
    x ∈ initialInterval.full ↔ innerRadius ≤ Real.exp x ∧ Real.exp x ≤ outerRadius := by
  change Real.log innerRadius ≤ x ∧ x ≤ Real.log outerRadius ↔ _; rw [← Real.exp_le_exp (x := Real.log innerRadius), ← Real.exp_le_exp (y := Real.log outerRadius), Real.exp_log, Real.exp_log]; all_goals norm_num [innerRadius, outerRadius]

lemma mem_initial_region (x : ProductPlane) :
    point x ∈ TorusEmbedding.id.region initialInterval.full ↔ ‖x.1‖ ≤ 1 ∧ innerRadius ≤ ‖x.2‖ ∧
      ‖x.2‖ ≤ outerRadius := by
  constructor
  · rintro ⟨z, ⟨v, m⟩, q⟩; rw [← show (z.1.1, logPolar (z.1.2, z.2)) = x from OnePoint.coe_injective q]
    change ‖z.1.1‖ ≤ _ ∧ _; exact ⟨(mem_solidTorus _).1 v, by simp only [norm_logPolar]; exact (exp_range _).1 m⟩
  rintro ⟨b, h⟩
  obtain ⟨⟨u, t⟩, m⟩ :=
    (subset_of_eq range_logPolar.symm) (show x.2 ∈ ({0}ᶜ : Set _) from norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num [innerRadius] : 0< innerRadius) h.1))
  refine ⟨((x.1, u), t), ⟨(mem_solidTorus _).mpr b, (exp_range t).mpr ?_⟩,
      congrArg point (Prod.ext rfl m)⟩
  rw [← (show Real.exp t = ‖x.2‖ from (norm_logPolar (u, t)).symm.trans (congrArg Norm.norm m))] at h; exact h

end InitialCollar
open InitialCollar

structure StandardAttachingMap (H : FramedRegion) : Prop where
  chart : H.attachingMap = attachingMap
  placement : ∃ r : ℝ, 0 < r ∧ H.carrier ⊆ point '' Metric.ball (0 : ProductPlane) r
  interior_disjoint : Disjoint (interior H.carrier) attachingCollar

namespace StandardAttachingMap
variable {H : FramedRegion} (h : StandardAttachingMap H)

def initialRegion : RegionPair := {
 embedding := TorusEmbedding.id
 interval := initialInterval
 split := none
 framedRegion := H
 radius := expParam
 ball := point '' closedBall (0 : ProductPlane) h.placement.choose
 isChartBall := IsChartBall.image_closedBall dimension OnePoint.isOpenEmbedding_coe 0
   h.placement.choose_spec.1
 subset_interior := by
   rw [interior_image (closedBall (0 : ProductPlane) _)
       (show IsOpenEmbedding point from OnePoint.isOpenEmbedding_coe),
     interior_closedBall 0 h.placement.choose_spec.1.ne']
   exact h.placement.choose_spec.2
}
variable {f : FramedRegion → Prop} (u : f H)

private abbrev identityGraph :=
  Topology.CompactGraph.refl (show IsCompact attachingCollar from compact_band ..)

private def initialSets := ({innerBidisk, exterior} : Set (Set ModelSphere))

private lemma union_initialSets : ⋃₀ initialSets = innerBidisk ∪ exterior := by simp [initialSets]

private theorem compatible : h.initialRegion.Compatible identityGraph (⋃₀ initialSets) := by
  rw [union_initialSets]; constructor
  · intro x y k t; apply Topology.CompactGraph.refl_rel.mpr
    change collarMap ((circleVec x, y), k) ∈ attachingCollar ∧ _
    exact ⟨(mem_band _ 1 3 outerRadius).2 ⟨⟨by change ‖circleVec x‖≤_; rw [norm_circleVec]; norm_num,
      by change 1≤‖circleVec x‖; exact (norm_circleVec x).ge⟩,(norm_logPolar ..) ▸ ((exp_range k).1 t).2⟩,
      by change _=H.attachingMap _; rw [h.chart]; rfl⟩
  · rintro _ ⟨⟨z, ⟨c, v⟩, rfl⟩, a⟩; apply mem_image_of_mem _
      (show z ∈ boundaryTorus ×ˢ _ from ⟨(mem_boundaryTorus _).2 (le_antisymm ((mem_solidTorus _).1 c) ((mem_band _ 1 3 outerRadius).1 a).1.2), v⟩)
  · exact h.interior_disjoint
  · unfold RegionPair.modelRegion RegionPair.remainder; rw [show h.initialRegion.split.remainder = h.initialRegion.interval.full from Split.remainder_none]; simp
  apply Finite.subset ((finite_singleton initialInterval.left).insert initialInterval.right)
  rintro _ ⟨z, ⟨t, v⟩, rfl⟩
  have i : z.2 ∈ initialInterval.full :=
    Split.remainder_none ▸ (show z.2 ∈ Split.remainder (p := initialInterval) none from t.2)
  have x := (exp_range _).mp i
  rcases v with v|v
  · have k : Real.exp z.2 ≤ innerRadius :=
      (show ‖logPolar (z.1.2, z.2)‖ = Real.exp z.2 from norm_logPolar _) ▸
        ((Bidisk.mem_closed (x := (z.1.1, logPolar (z.1.2, z.2)))).1 v).2
    exact Or.inr (mem_singleton_iff.mpr ((Real.log_exp z.2) ▸ congrArg Real.log
          (le_antisymm k x.1)))
  apply Or.inl
  have q : Real.exp z.2 = outerRadius :=
    le_antisymm x.2 (le_of_not_gt (fun k => v (Bidisk.mem_open.mpr
    (show ‖z.1.1‖<3 ∧ ‖logPolar (z.1.2,z.2)‖<outerRadius from ⟨((mem_solidTorus _).1 t.1).trans_lt (by norm_num), (norm_logPolar ..).symm ▸ k⟩))))
  exact ((Real.log_exp z.2) ▸ congrArg Real.log q)

private abbrev axisPoint (t : ℝ) : ModelSphere :=
  point (t • circleVec basepoint, (0 : Topology.Cell.Plane))

private theorem axis_mem_band {t a b c} (p : 0 ≤ t) :
    axisPoint t ∈ annularBand a b c ↔ (t ≤ b ∧ a ≤ t) ∧ 0 ≤ c := by
  rw [axisPoint, mem_band, norm_smul_of_nonneg p, norm_circleVec, mul_one]; simp

private lemma axis_mem_bidisk {t} (u : 0 ≤ t) : axisPoint t ∈ innerBidisk ↔ t ≤ 1 := by
  unfold innerBidisk axisPoint; rw [Bidisk.mem_closed, norm_smul_of_nonneg u, norm_circleVec]; norm_num [innerRadius]

private lemma axis_mem_exterior {t} (u : 0 ≤ t) : axisPoint t ∈ exterior ↔ 3 ≤ t := by
  unfold exterior axisPoint; rw [mem_compl_iff, Bidisk.mem_open, norm_smul_of_nonneg u, norm_circleVec]; norm_num [outerRadius]

private lemma axis_avoids_region (t : ℝ) : axisPoint t ∉ h.initialRegion.modelRegion := fun k => by
  have H : innerRadius ≤ ‖(0 : Topology.Cell.Plane)‖ := ((mem_initial_region _).mp k).2.1; norm_num [innerRadius] at H

private theorem axis_inner_frontier : axisPoint 1 ∈ frontier innerBidisk := by
  rw [frontier, show interior innerBidisk = _ from Bidisk.interior_closed zero_lt_one
      (by norm_num [innerRadius] : 0 < innerRadius), (show IsCompact innerBidisk from Bidisk.compact 1
        innerRadius) |>.isClosed.closure_eq]
  constructor; exact (axis_mem_bidisk zero_le_one).2 le_rfl
  unfold axisPoint; rw [Bidisk.mem_open]; simp

private theorem axis_outer_frontier : axisPoint 3 ∈ frontier exterior := by
  unfold exterior; rw [frontier_compl, frontier]; constructor
  · apply mem_closure_image OnePoint.continuous_coe.continuousAt
    unfold Bidisk.openProd; rw [closure_prod_eq, closure_ball _ (by norm_num), closure_ball _ (by norm_num [outerRadius])];
    change _ ∈ Bidisk.closedProd 3 outerRadius; constructor
    · rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), norm_circleVec,
          mul_one]
    exact mem_closedBall_self (by norm_num [outerRadius])
  intro t; exact ((axis_mem_exterior (by norm_num : (0 : ℝ) ≤ 3)).2 le_rfl) (interior_subset t)

def initialStage (u : f H) : PartialIdentification f where
 source := attachingCollar
 target := attachingCollar
 graph := identityGraph
 connected_target := connected_collar
 Index := Unit
 regions _ := h.initialRegion
 collapsedSets := initialSets
 finite_collapsedSets:= by simp [initialSets]
 compatible _ := h.compatible
 valid _ := u
 disjoint_regions := fun _ _ t => (t (Subsingleton.elim ..)).elim
 disjoint_balls := fun _ _ t => (t (Subsingleton.elim ..)).elim
 exact_cover x t := by
   rw [union_initialSets, iUnion_const]
   by_cases e : x ∈ exterior; exact Or.inl (.inr e)
   have v : x ∈ Bidisk.openSet 3 outerRadius := not_not.mp e
   obtain ⟨x, w, rfl⟩ := v
   have v : ‖x.1‖ < 3 ∧ ‖x.2‖ < outerRadius := ⟨mem_ball_zero_iff.mp w.1, mem_ball_zero_iff.mp w.2⟩
   have V : ‖x.1‖ ≤ 1 :=
     le_of_not_ge fun i => t ((mem_band x 1 3 outerRadius).2 ⟨⟨v.1.le, i⟩, v.2.le⟩)
   by_cases q : innerRadius ≤ ‖x.2‖; exact Or.inr ((mem_initial_region _).2 ⟨V, q, v.2.le⟩)
   exact Or.inl (.inl (Bidisk.mem_closed.2 ⟨V, le_of_not_ge q⟩))
 disjoint_collapsedSets := by
   intro i t j u v; rcases t with t|t <;> rcases u with u|u <;> simp_all only [mem_singleton_iff] <;> subst i <;> subst j
   all_goals first | contradiction | exact disjoint | exact disjoint.symm
 compact _ t := by
   rcases (show _=innerBidisk ∨ _=exterior from t) with h|h <;> subst_eqs
   · exact Bidisk.compact _ _
   exact (Bidisk.isOpen_openSet _ _).isClosed_compl.isCompact
 shrinkable _ t := by
   rcases (show _=innerBidisk ∨ _=exterior from t) with h|h <;> subst_eqs
   · exact Bidisk.shrinkable_closed zero_lt_one (by norm_num [innerRadius] : 0 < innerRadius)
   exact Bidisk.shrinkable_compl (by norm_num) (by norm_num [outerRadius] : 0 < outerRadius)
 nontrivial _ t := by
   rcases (show _=innerBidisk ∨ _=exterior from t) with h|h <;> subst_eqs
   · refine ⟨_, (axis_mem_bidisk (t := 0) le_rfl).mpr zero_le_one, _,
         (axis_mem_bidisk zero_le_one).mpr le_rfl, ?_⟩
     intro v; have q : ((0 : ℝ) • circleVec basepoint) = (1 : ℝ) • circleVec basepoint := congrArg Prod.fst (OnePoint.coe_injective v)
     have v := congrArg Norm.norm q; simp at v
   exact ⟨_, (axis_mem_exterior (t := 3) (by norm_num)).mpr le_rfl,∞, infty_notMem_image,
       OnePoint.coe_ne_infty _⟩
 witness _ t := by
   rw [iUnion_const]
   rcases (show _=innerBidisk ∨ _=exterior from t) with d|d <;> subst_eqs
   · exact ⟨_, axis_inner_frontier, (axis_mem_band zero_le_one).mpr (by norm_num [outerRadius]),
         notMem_subset RegionPair.remainder_subset (h.axis_avoids_region 1)⟩
   exact ⟨_, axis_outer_frontier, (axis_mem_band (by norm_num : (0 : ℝ) ≤ 3)).mpr
       (by norm_num [outerRadius]), notMem_subset RegionPair.remainder_subset
       (h.axis_avoids_region 3)⟩

lemma initialSet_cases (i) (t : i ∈ (h.initialStage u).collapsedSets) :
    i = innerBidisk ∨ i = exterior := t

lemma exterior_mem : exterior ∈ (h.initialStage u).collapsedSets := Or.inr rfl

lemma graph_fixes (x) (t : x ∈ attachingCollar) : (h.initialStage u).graph.rel x x :=
  (show identityGraph.rel x x from by apply Topology.CompactGraph.refl_rel.mpr; exact ⟨t, rfl⟩)

lemma initial_openRegions : (h.initialStage u).openRegions = interior H.carrier :=
  show (⋃ _ : Unit, interior H.carrier) = _ from iUnion_const _

lemma initial_remainder :
    (h.initialStage u).remainder = TorusEmbedding.id.region initialInterval.full := by
  change (⋃ _ : Unit, h.initialRegion.remainder) = _; rw [iUnion_const, RegionPair.remainder,
    show h.initialRegion.split.remainder = h.initialRegion.interval.full from Split.remainder_none]; rfl

end StandardAttachingMap
end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
  OAI.Topology.InvarianceOfDomain.OnePointInversion InitialCollar
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint
  OAI.Topology.Shrinking.NullFamily

noncomputable section

structure AdmissibleOpen (H : FramedRegion) (O : Set ModelSphere) : Prop where
  standard : StandardAttachingMap H
  isOpen : IsOpen O
  outside_cases : ∀ y, y ∉ O →
     (∃ x, point x = y ∧ point x ∈ attachingCollar ∧ 3/2 < ‖x.1‖) ∨
     ∃ C X, IsPreconnected C ∧ y ∈ C ∧ X ∈ C ∧ X ∈ attachingCollar ∧ X ∈ exterior ∧
        Disjoint C (interior H.carrier) ∧ C∩attachingCollar ⊆ exterior

namespace AdmissibleOpen
variable {f : FramedRegion→Prop} {H : FramedRegion} {O : Set ModelSphere}
  (c : f H) (p : AdmissibleOpen H O) (d : Tower (p.standard.initialStage c))

local instance : SimplyConnectedSpace ModelSphere := simplyConnected_onePoint dimension
local instance {f : FramedRegion→Prop} {s : PartialIdentification f} (d : Tower s) : SimplyConnectedSpace (↥(d.ballLimitᶜ)) := d.nestedBalls.simplyConnected_compl
local instance {f : FramedRegion→Prop} {s : PartialIdentification f} (d : Tower s) : LocallyPathConnectedSpace ↥(d.ballLimitᶜ) := d.nestedBalls.closed_limit.isOpen_compl.locallyPathConnectedSpace

abbrev exteriorFiber : d.collapsedSets := ⟨exterior, d.initial_subset (p.standard.exterior_mem c)⟩

private theorem projection_constant {C : Set ModelSphere} (v : IsPreconnected C)
    (b : C∩d.targetClosure ⊆ attachingCollar ∩ exterior) :
    (d.commonQuotientData.rightProj '' C).Subsingleton := by
  refine d.commonQuotientData.nullFamily.nullFibers.countable.isTotallyDisconnected _ ?_
    (v.image _ d.commonQuotientData.continuous_rightProj.continuousOn)
  rintro _ ⟨y, k, rfl⟩; by_cases e : y ∈ d.targetClosure
  · have W := b ⟨k, e⟩; rw [← d.commonQuotientData.proj_eq (d.extends_initial.maps (p.standard.graph_fixes c y W.1))]
    exact (d.commonQuotientData.multiple_left_iff y).2 (mem_iUnion.mpr ⟨exteriorFiber c p d, W.2⟩)
  exact d.commonQuotientData.multiple_of_outside e

private lemma projects_to_infty {x} (h : x ∈ exterior) (s : x ∈ attachingCollar)
    {C : Set ModelSphere}(l : IsPreconnected C)(k : Disjoint C (interior H.carrier))
    (b : C∩attachingCollar ⊆ exterior)
    (t : x ∈ C) {y} (u : y ∈ C) : d.commonQuotientData.rightProj y =
      d.commonQuotientData.leftProj ∞ := by
  have i : C∩ d.targetClosure ⊆ attachingCollar∩ exterior := by
    intro x v; have P : x ∈ attachingCollar := by
      by_contra H
      exact disjoint_left.mp k v.1 ((p.standard.initial_openRegions c) ▸ d.targetClosure_diff
          ⟨v.2, H⟩)
    exact ⟨P, b ⟨v.1, P⟩⟩
  rw [(projection_constant c p d l i) (mem_image_of_mem _ u)
    (mem_image_of_mem _ t),
    ← d.commonQuotientData.proj_eq (d.extends_initial.maps (p.standard.graph_fixes c _ s))]
  exact (d.commonQuotientData.mem_fiber (i := exteriorFiber c p d) (x:=∞) infty_notMem_image).2 h

/-- A point paired with a point of the inner bidisk lies in the prescribed open set. -/
theorem mem_open {x y} (m : x ∈ Bidisk.closed (3/2) (1/2)) (b : d.commonQuotientData.Related x y) :
    y ∈ O := by
  have e : y ∉ d.commonQuotientData.rightProj ⁻¹' {d.commonQuotientData.leftProj ∞} := by
    intro k; have l := (d.commonQuotientData.mem_fiber (i := exteriorFiber c p d) (x:=∞) infty_notMem_image).1 (((d.commonQuotientData.related_iff _ _).1 b).trans k)
    exact (show x ∈ exterior from l) (image_mono (prod_mono (closedBall_subset_ball (by norm_num))
          (closedBall_subset_ball (by norm_num [outerRadius]))) m)
  by_contra z
  obtain h|⟨C,X,c',u,t,w,r,k,v⟩:=p.outside_cases y z
  rotate_left
  · exact e (projects_to_infty c p d r w c' k v t u)
  obtain ⟨y, rfl, w, h⟩ := h
  have u:1<‖y.1‖:=by linarith
  have k := d.commonQuotientData.proj_eq (d.extends_initial.maps (p.standard.graph_fixes c _ w)); replace k := ((d.commonQuotientData.related_iff _ _).1 b).trans k.symm
  rcases (d.nullFamily.proj_eq_iff x _).1 k with rfl|⟨i,a,g⟩
  · have m := Bidisk.mem_closed.mp m |>.1; linarith
  by_cases j : ↑i ∈ (p.standard.initialStage c).collapsedSets
  · rcases p.standard.initialSet_cases c _ j with j|j
    · exact not_le_of_gt u (Bidisk.mem_closed.mp (show point y ∈ innerBidisk from j ▸ g)).1
    apply e; exact ((d.commonQuotientData.proj_eq_iff_touches (i := exteriorFiber c p d) (x:=∞) infty_notMem_image _).2 (Or.inl ⟨point y, show point y ∈ exterior from j ▸ g, d.extends_initial.maps (p.standard.graph_fixes c _ w)⟩)).symm
  exact not_le_of_gt u ((mem_initial_region y).1 (p.standard.initial_remainder c ▸
        d.subset_initial_remainder (show i.val ∈ d.collapsedSets \ _ from ⟨i.prop, j⟩) g)).1

def fixedBand := annularBand (5/4) (5/2) innerRadius

lemma band_subset_collar : fixedBand ⊆ attachingCollar :=
  band_mono (by norm_num) (by norm_num) (by norm_num [innerRadius, outerRadius])

private lemma band_avoids_fibers : Disjoint fixedBand (⋃ i, d.fiberSet i) := by
  apply disjoint_iUnion_right.mpr; intro i
  apply disjoint_left.mpr; rintro y ⟨t, h, rfl⟩ g
  have q := ((mem_band t (5/4) (5/2) innerRadius).1 (mem_image_of_mem point h))
  by_cases k : ↑i ∈ (p.standard.initialStage c).collapsedSets
  · rcases p.standard.initialSet_cases c _ k with k|k
    · have m := ((Bidisk.mem_closed (s := 1) (t := innerRadius)).mp (show point t ∈ innerBidisk from k ▸ g)).1; linarith [q.1.2]
    exact (show point t ∈ exterior from k ▸ g) (Bidisk.mem_open.mpr
        ⟨by linarith [q.1.1], lt_of_le_of_lt q.2 (by norm_num [innerRadius, outerRadius])⟩)
  have M : point t ∈ (p.standard.initialStage c).remainder :=
    d.subset_initial_remainder (show i.val ∈ d.collapsedSets \ _ from ⟨i.prop, k⟩) g
  have f := ((mem_initial_region t).1 (p.standard.initial_remainder c ▸ M)).1; linarith [q.1.2]

private theorem exists_cell :
    ∃ s t : Set ModelSphere, Topology.Cell.IsCell 4 s t ∧ sᶜ ⊆ fixedBand ∧ t ⊆ fixedBand := by
  let x : ProductPlane := ((2, 0), 0)
  have h : point '' (closedBall x (1/4)) ⊆ fixedBand := by
    refine image_mono fun y v => ⟨?_, ?_⟩
    · have h : ‖x.1‖=2 := by norm_num [x,Prod.norm_def]
      have k : dist x.1 y.1 ≤ 1/4 := (le_max_left ..).trans (mem_closedBall'.mp v)
      constructor
      · apply mem_closedBall_zero_iff.mpr; linarith [dist_triangle_left (0 : Topology.Cell.Plane) y.1 x.1, dist_zero_right y.1, dist_zero_right x.1, dist_zero_left y.1, dist_comm y.1 x.1]
      rw [mem_ball_zero_iff]; have k' := abs_le.mp ((abs_norm_sub_norm_le x.1 y.1).trans k); linarith [k'.2]
    apply mem_closedBall_zero_iff.mpr; have i : dist y.2 0 ≤ 1/4 := (le_max_right ..).trans (mem_closedBall.mp v)
    rw [dist_zero_right] at i; exact i.trans (by norm_num [innerRadius])
  let g := ((IsometryEquiv.addLeft x).toHomeomorph).onePointCongr
  have f : g '' (point '' ball (0 : ProductPlane) (1/4)) = point '' ball x (1/4) := by
    rw [show g '' (point '' _) = point '' ((IsometryEquiv.addLeft x).toHomeomorph '' ball
          (0 : ProductPlane) (1/4)) from ?hh]
    case hh => rw [image_image,image_image]; rfl
    rw [show (IsometryEquiv.addLeft x).toHomeomorph '' _ =
        _ from (IsometryEquiv.addLeft x).image_ball (0 : ProductPlane) (1/4)]
    simp
  have l :
      g '' (point '' Metric.sphere (0 : ProductPlane) (1/4)) = point '' Metric.sphere x (1/4) := by
    rw [show g '' (point '' _) = point '' ((IsometryEquiv.addLeft x).toHomeomorph '' sphere
          (0 : ProductPlane) (1/4)) from ?hh]
    case hh => rw [image_image,image_image]; rfl
    rw [show (IsometryEquiv.addLeft x).toHomeomorph '' _ =
        _ from (IsometryEquiv.addLeft x).image_sphere (0 : ProductPlane) (1/4)]
    simp
  let e := (OnePointInversion.inversionHomeo ProductPlane).trans g
  have u :
      e '' (point '' closedBall (0 : ProductPlane) (1/4 : ℝ)⁻¹) = (point '' ball x (1/4))ᶜ := by
    change (⇑g ∘ ⇑(OnePointInversion.inversionHomeo ProductPlane)) '' _ = _; rw [image_comp, OnePointInversion.image_closedBall _ (by norm_num), inv_inv, Homeomorph.image_compl, f]
  have E :
      e '' (point '' Metric.sphere (0 : ProductPlane) (1/4 : ℝ)⁻¹) = point '' Metric.sphere x
        (1/4) := by
    change (⇑g ∘ ⇑(OnePointInversion.inversionHomeo ProductPlane)) '' _ = _; rw [image_comp, OnePointInversion.image_sphere _ (by norm_num), inv_inv, l]
  let p := (1/4 : ℝ)⁻¹
  have N :
      Topology.Cell.IsCell 4 (closedBall (0 : ProductPlane) p)
        (Metric.sphere (0 : ProductPlane) p) := by
    rw [← frontier_closedBall _ (by unfold p; norm_num : p ≠ 0)]; exact Topology.Cell.IsCell.convex dimension (convex_closedBall ..) (isCompact_closedBall ..)
      ⟨0, by rw [interior_closedBall _ (by unfold p; norm_num : p ≠ 0)]; exact mem_ball_self (by norm_num [p])⟩
  refine ⟨_, _, ((N.image (f := point) OnePoint.continuous_coe.continuousOn
          OnePoint.coe_injective.injOn).image e.continuous.continuousOn e.injective.injOn), ?_,
      E.symm ▸ ((image_mono sphere_subset_closedBall).trans h)⟩
  rw [u, compl_compl]; exact (image_mono ball_subset_closedBall).trans h

include p c
omit d in
lemma move_bidisk_into_open (F : AdmitsRefinement f) :
    ∃ e : ModelSphere ≃ₜ ModelSphere, EqOn e id fixedBand ∧
    MapsTo e (Bidisk.closed (3/2) (1/2)) (O) := by
  obtain ⟨d⟩ := Tower.exists_tower (p.standard.initialStage c) F
  obtain ⟨s, t, x, a, b⟩ := exists_cell
  obtain ⟨f, v, r⟩ :=
    d.commonQuotientData.move_into_nhds 4 x a b ((compact_band ..).isClosed)
      (band_avoids_fibers c p d)
    (fun a t => d.extends_initial.maps (p.standard.graph_fixes c _ (band_subset_collar t)))
    ((Bidisk.compact ..).isClosed) p.isOpen (fun _ x _ => p.mem_open c d x)
  exact ⟨f, v, r⟩

end AdmissibleOpen
end

end OAI.Geometry.DiskEmbedding.Replication
