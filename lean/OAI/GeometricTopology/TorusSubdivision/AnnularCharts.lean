module

public import OAI.GeometricTopology.TorusSubdivision.Rectangle

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain Point
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

abbrev outerRadius : ℝ := 3/4
abbrev innerRadius : ℝ := 5/8

namespace InitialBand
def innerSet := Rect.closed 1 innerRadius
def exteriorSet := (Rect.openBoxes 3 outerRadius)ᶜ
def strip (a b c : ℝ) := point '' ((closedBall (0 : Plane) b \ ball 0 a) ×ˢ closedBall (0 : Plane) c)
def outerAnnulus := strip 1 3 outerRadius

abbrev standardAttachment (v : SquareBoundary × Disk) : CompactifiedSpace :=
    point (circlePoint v.1, v.2.val)

@[simp] theorem mem_strip (x : PlaneProduct) (a b c) : point x ∈ strip a b c ↔ (‖x.1‖ ≤ b ∧ a ≤ ‖x.1‖) ∧ ‖x.2‖ ≤ c := by
  simp [strip]
lemma annulus_mono {a b c A B C} (t : A ≤ a) (m : b ≤ B) (v : c ≤ C) : strip a b c ⊆ strip A B C := by
  refine image_mono (prod_mono (sdiff_subset_sdiff (closedBall_subset_closedBall m) (ball_subset_ball t))
    (closedBall_subset_closedBall v))
lemma isCompact_strip (a b c) : IsCompact (strip a b c) :=
    (((isCompact_closedBall ..).inter_right isOpen_ball.isClosed_compl).prod (isCompact_closedBall ..)).image OnePoint.continuous_coe
lemma annulus_big : IsConnected outerAnnulus := by
  refine IsConnected.image ?_ point OnePoint.continuous_coe.continuousOn -- binder order?
  refine IsConnected.prod ?_ ((convex_closedBall (0 : Plane) outerRadius).isConnected ⟨0, mem_closedBall_self (by norm_num [outerRadius])⟩)
  have h : closedBall (0 : Plane) 3 \ ball 0 1 = expPolar '' ((univ : Set SquareBoundary) ×ˢ Icc 0 (Real.log 3)) := by
    ext x; constructor
    · rintro ⟨k, b⟩
      have d : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (le_of_not_gt (mt mem_ball_zero_iff.mpr b)))
      obtain ⟨u, rfl⟩ := subset_of_eq cone_range.symm d
      refine mem_image_of_mem _ (show u ∈ _ from ⟨mem_univ _,?_⟩); rw [mem_closedBall_zero_iff, norm_cone] at k; rw [mem_ball_zero_iff, norm_cone] at b
      exact ⟨Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact le_of_not_gt b),
       Real.exp_le_exp.mp (by rw [Real.exp_log (by norm_num)]; exact k)⟩
    rintro ⟨u, k, rfl⟩; refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff, norm_cone]; exact le_trans (Real.exp_le_exp.mpr k.2.2) (Real.exp_log (by norm_num : (0 : ℝ)<3)).le
    rw [mem_ball_zero_iff, norm_cone]; exact not_lt.mpr (Real.exp_zero ▸ Real.exp_le_exp.mpr k.2.1)
  rw [h]; refine (isConnected_univ.prod (isConnected_Icc (Real.log_nonneg ?_))).image _ cone_open.continuous.continuousOn; norm_num
lemma disjoint_inner_exterior : Disjoint innerSet exteriorSet := by
  apply disjoint_compl_right_iff_subset.mpr; exact image_mono (prod_mono (closedBall_subset_ball (by norm_num))
    (closedBall_subset_ball (by norm_num [innerRadius, outerRadius])))

def initialInterval : HeightInterval :=
    ⟨Real.log innerRadius, Real.log outerRadius, (Real.log_lt_log_iff (by norm_num [innerRadius]) (by norm_num [outerRadius])).mpr
  (by norm_num [innerRadius, outerRadius])⟩
def initialProfile : RadiusProfile initialInterval where
 r := Real.exp
 continuousOn := Real.continuous_exp.continuousOn
 strictMonoOn := Real.exp_strictMono.strictMonoOn _
 pos := Real.exp_pos _
 bound := by change Real.exp (Real.log outerRadius) < _; rw [Real.exp_log]; all_goals norm_num [outerRadius]

lemma exp_range (x : ℝ) : x ∈ initialInterval.closedInterval ↔ innerRadius ≤ Real.exp x ∧ Real.exp x ≤ outerRadius := by
  change Real.log innerRadius ≤ x ∧ x ≤ Real.log outerRadius ↔ _; rw [← Real.exp_le_exp (x := Real.log innerRadius), ← Real.exp_le_exp (y := Real.log outerRadius), Real.exp_log, Real.exp_log]; all_goals norm_num [innerRadius, outerRadius]
lemma mem_initialBand (x : PlaneProduct) :
    point x ∈ TorusChart.id.region initialInterval.closedInterval ↔ ‖x.1‖ ≤ 1 ∧ innerRadius ≤‖x.2‖ ∧ ‖x.2‖ ≤ outerRadius := by
  constructor
  · rintro ⟨z, ⟨v, m⟩, q⟩; rw [← show (z.1.1, expPolar (z.1.2, z.2)) = x from OnePoint.coe_injective q]
    change ‖z.1.1‖ ≤ _ ∧ _; exact ⟨(mem_solid _).1 v, by simp only [norm_cone]; exact (exp_range _).1 m⟩
  rintro ⟨b, h⟩
  obtain ⟨⟨u, t⟩, m⟩ := (subset_of_eq cone_range.symm) (show x.2 ∈ ({0}ᶜ : Set _) from norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num [innerRadius] : 0< innerRadius) h.1))
  refine ⟨((x.1, u), t), ⟨(mem_solid _).mpr b, (exp_range t).mpr ?_⟩, congrArg point (Prod.ext rfl m)⟩
  rw [← (show Real.exp t = ‖x.2‖ from (norm_cone (u, t)).symm.trans (congrArg Norm.norm m))] at h; exact h
lemma exists_preimage (x : PlaneProduct) (p : point x ∈ Rect.closed 1 1)
    (k : point x ∈ outerAnnulus) :
    ∃ v, point x = standardAttachment v := by
  obtain ⟨⟨a, b⟩, c⟩ := (mem_strip x 1 3 outerRadius).1 k
  have W := Rect.mem_closed.mp p
  exact ⟨(boundaryEquivSphere.symm ⟨x.1, mem_sphere_zero_iff_norm.mpr (le_antisymm W.1 b)⟩, ⟨x.2, mem_closedBall_zero_iff.mpr W.2⟩), rfl⟩
end InitialBand
open InitialBand

/-- initial factory footprint: annulus mount requested only for P use (not in this structure). -/
structure InitialAttachment (H : AttachingRegion) : Prop where
  chart : H.attachingMap = standardAttachment
  placement : ∃ r : ℝ, 0<r ∧ H.carrier ⊆ point '' Metric.ball (0 : PlaneProduct) r
  interior_disjoint : Disjoint (interior H.carrier) outerAnnulus

namespace InitialAttachment
variable {H : AttachingRegion} (h : InitialAttachment H)
def initialCell : SubdivisionCell := {
 chart := TorusChart.id
 I := initialInterval
 subdivision := none
 region := H
 profile := initialProfile
 ball := point '' closedBall (0 : PlaneProduct) h.placement.choose
 coordinateBall := CoordinateBall.coordinateBall_image finrank_planeProduct OnePoint.isOpenEmbedding_coe 0 h.placement.choose_spec.1
 region_subset := by
   rw [inside_map (closedBall (0 : PlaneProduct) _) (show IsOpenEmbedding point from OnePoint.isOpenEmbedding_coe),
     interior_closedBall 0 h.placement.choose_spec.1.ne']
   exact h.placement.choose_spec.2
}
variable {f : AttachingRegion → Prop} (u : f H)
abbrev initialGraph := CompactGraph.refl (show IsCompact outerAnnulus from isCompact_strip ..)

def initialCollapseSets := ({innerSet, exteriorSet} : Set (Set CompactifiedSpace))
lemma union_collapseSets :
    ⋃₀ initialCollapseSets = innerSet ∪ exteriorSet := by simp [initialCollapseSets]

theorem join_pro : h.initialCell.Compatible initialGraph (⋃₀ initialCollapseSets) := by
  rw [union_collapseSets]; constructor
  · intro x y k t; apply CompactGraph.refl_iff.mpr
    change bandEmbedding ((circlePoint x, y), k) ∈ outerAnnulus ∧ _
    exact ⟨(mem_strip _ 1 3 outerRadius).2 ⟨⟨by change ‖circlePoint x‖ ≤ _; rw [norm_ring]; norm_num,
      by change 1 ≤‖circlePoint x‖; exact (norm_ring x).ge⟩, (norm_cone ..) ▸ ((exp_range k).1 t).2⟩,
      by change _ = H.attachingMap _; rw [h.chart]; rfl⟩
  · rintro _ ⟨⟨z, ⟨c, v⟩, rfl⟩, a⟩; apply mem_image_of_mem _
      (show z ∈ boundaryTorus ×ˢ _ from ⟨(mem_boundaryTorus _).2 (le_antisymm ((mem_solid _).1 c) ((mem_strip _ 1 3 outerRadius).1 a).1.2), v⟩)
  · exact h.interior_disjoint
  · unfold SubdivisionCell.wholeBand SubdivisionCell.remainder; rw [show h.initialCell.subdivision.heightUnion = h.initialCell.I.closedInterval from IntervalSubdivision.when_none]; simp
  apply Finite.subset ((finite_singleton initialInterval.a).insert initialInterval.z)
  rintro _ ⟨z, ⟨t, v⟩, rfl⟩
  have i : z.2 ∈ initialInterval.closedInterval := IntervalSubdivision.when_none ▸ (show z.2 ∈ IntervalSubdivision.heightUnion (p := initialInterval) none from t.2)
  have x := (exp_range _).mp i
  rcases v with v|v
  · have k : Real.exp z.2 ≤ innerRadius := (show ‖expPolar (z.1.2, z.2)‖= Real.exp z.2 from norm_cone _) ▸ ((Rect.mem_closed (x := (z.1.1, expPolar (z.1.2, z.2)))).1 v).2
    exact Or.inr (mem_singleton_iff.mpr ((Real.log_exp z.2) ▸ congrArg Real.log (le_antisymm k x.1)))
  apply Or.inl
  have q : Real.exp z.2 = outerRadius := le_antisymm x.2 (le_of_not_gt (fun k => v (Rect.mem_openBox.mpr
    (show ‖z.1.1‖<3 ∧ ‖expPolar (z.1.2, z.2)‖<outerRadius from ⟨((mem_solid _).1 t.1).trans_lt (by norm_num), (norm_cone ..).symm ▸ k⟩))))
  exact ((Real.log_exp z.2) ▸ congrArg Real.log q)

-- choose marker x coordinates (‖x‖ =1, v=0 on center); cold infinity and large
abbrev radialPoint (t : ℝ) : CompactifiedSpace := point (t • circlePoint markedAngle, (0 : Plane))
theorem bright_mark {t a b c} (p : 0 ≤ t) : radialPoint t ∈ strip a b c ↔
    (t ≤ b ∧ a ≤ t) ∧ 0 ≤ c := by
  rw [radialPoint, mem_strip, norm_smul_of_nonneg p, norm_ring, mul_one]; simp
lemma inner_mark {t} (u : 0 ≤ t) : radialPoint t ∈ innerSet ↔ t ≤ 1 := by
  unfold innerSet radialPoint; rw [Rect.mem_closed, norm_smul_of_nonneg u, norm_ring]; norm_num [innerRadius]
lemma exterior_mark {t} (u : 0 ≤ t) : radialPoint t ∈ exteriorSet ↔ 3 ≤ t := by
  unfold exteriorSet radialPoint; rw [mem_compl_iff, Rect.mem_openBox, norm_smul_of_nonneg u, norm_ring]; norm_num [outerRadius]

lemma radialPoint_outside (t : ℝ) : radialPoint t ∉ h.initialCell.wholeBand := fun k => by
  have H : innerRadius ≤‖(0 : Plane)‖ := ((mem_initialBand _).mp k).2.1; norm_num [innerRadius] at H
theorem heart_m : radialPoint 1 ∈ frontier innerSet := by
  rw [frontier, show interior innerSet = _ from Rect.interior_box zero_lt_one (by norm_num [innerRadius] : 0< innerRadius), (show IsCompact innerSet from Rect.compact 1 innerRadius) |>.isClosed.closure_eq]
  constructor; exact (inner_mark zero_le_one).2 le_rfl
  unfold radialPoint; rw [Rect.mem_openBox]; simp
theorem exterior_m : radialPoint 3 ∈ frontier exteriorSet := by
  unfold exteriorSet; rw [frontier_compl, frontier]; constructor
  · apply mem_closure_image OnePoint.continuous_coe.continuousAt
    unfold Rect.radii; rw [closure_prod_eq, closure_ball _ (by norm_num), closure_ball _ (by norm_num [outerRadius])];
    change _ ∈ Rect.closedBox 3 outerRadius; constructor
    · rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), norm_ring, mul_one]
    exact mem_closedBall_self (by norm_num [outerRadius])
  intro t; exact ((exterior_mark (by norm_num : (0 : ℝ) ≤ 3)).2 le_rfl) (interior_subset t)
/-- Insert the central and the infinity gap, framing with plenty of untwisted known space across
`U∂⁻`. -/
def initialStage (u : f H) : SubdivisionStage f where
 modelSet := outerAnnulus
 ambientSet := outerAnnulus
 identification := initialGraph
 connected := annulus_big
 Index := Unit
 cells _ := h.initialCell
 collapseSets := initialCollapseSets
 finite_collapseSets := by simp [initialCollapseSets]
 compatible _ := h.join_pro
 refinable _ := u
 disjoint_models := fun _ _ t => (t (Subsingleton.elim ..)).elim
 disjoint_balls := fun _ _ t => (t (Subsingleton.elim ..)).elim
 exact_cover x t := by
   rw [union_collapseSets, iUnion_const]
   by_cases e : x ∈ exteriorSet; exact Or.inl (.inr e)
   have v : x ∈ Rect.openBoxes 3 outerRadius := not_not.mp e
   obtain ⟨x, w, rfl⟩ := v
   have v : ‖x.1‖<3 ∧ ‖x.2‖<outerRadius := ⟨mem_ball_zero_iff.mp w.1, mem_ball_zero_iff.mp w.2⟩
   have V : ‖x.1‖ ≤ 1 := le_of_not_ge fun i => t ((mem_strip x 1 3 outerRadius).2 ⟨⟨v.1.le, i⟩, v.2.le⟩)
   by_cases q : innerRadius ≤‖x.2‖; exact Or.inr ((mem_initialBand _).2 ⟨V, q, v.2.le⟩)
   exact Or.inl (.inl (Rect.mem_closed.2 ⟨V, le_of_not_ge q⟩))
 disjoint_collapseSets := by
   intro i t j u v; rcases t with t|t <;> rcases u with u|u <;> simp_all only [mem_singleton_iff] <;> subst i <;> subst j
   all_goals first | contradiction | exact disjoint_inner_exterior | exact disjoint_inner_exterior.symm
 compact_collapseSets _ t := by
   rcases (show _ = innerSet ∨ _ = exteriorSet from t) with h|h <;> subst_eqs
   · exact Rect.compact _ _
   exact (Rect.isOpen_box _ _).isClosed_compl.isCompact
 shrinkable _ t := by
   rcases (show _ = innerSet ∨ _ = exteriorSet from t) with h|h <;> subst_eqs
   · exact Rect.shrinkable_closed zero_lt_one (by norm_num [innerRadius] : 0 < innerRadius)
   exact Rect.shrinkable_exterior (by norm_num) (by norm_num [outerRadius] : 0 < outerRadius)
 nontrivial _ t := by
   rcases (show _ = innerSet ∨ _ = exteriorSet from t) with h|h <;> subst_eqs
   · refine ⟨_, (inner_mark (t := 0) le_rfl).mpr zero_le_one, _, (inner_mark zero_le_one).mpr le_rfl,?_⟩
     intro v; have q : ((0 : ℝ) • circlePoint markedAngle) = (1 : ℝ) • circlePoint markedAngle := congrArg Prod.fst (OnePoint.coe_injective v)
     have v := congrArg Norm.norm q; simp at v
   exact ⟨_, (exterior_mark (t := 3) (by norm_num)).mpr le_rfl,∞, far_free, OnePoint.coe_ne_infty _⟩
 witness _ t := by
   rw [iUnion_const]
   rcases (show _ = innerSet ∨ _ = exteriorSet from t) with d|d <;> subst_eqs
   · exact ⟨_, heart_m, (bright_mark zero_le_one).mpr (by norm_num [outerRadius]), notMem_subset SubdivisionCell.remainder_subset (h.radialPoint_outside 1)⟩
   exact ⟨_, exterior_m, (bright_mark (by norm_num : (0 : ℝ) ≤ 3)).mpr (by norm_num [outerRadius]), notMem_subset SubdivisionCell.remainder_subset (h.radialPoint_outside 3)⟩

lemma mem_collapseSets (i) (t : i ∈ (h.initialStage u).collapseSets) :
    i = innerSet ∨ i = exteriorSet := t
lemma inner_mem : innerSet ∈ (h.initialStage u).collapseSets := Or.inl rfl
lemma exterior_mem : exteriorSet ∈ (h.initialStage u).collapseSets := Or.inr rfl
lemma identity_on_annulus (x) (t : x ∈ outerAnnulus) :
    (h.initialStage u).identification.rel x x :=
    (show initialGraph.rel x x from by apply CompactGraph.refl_iff.mpr; exact ⟨t, rfl⟩)
lemma interior_initialRegion : (h.initialStage u).regionInteriors = interior H.carrier :=
    show (⋃ _ : Unit, interior H.carrier) = _ from iUnion_const _
lemma initial_remainder : (h.initialStage u).remainingBands = TorusChart.id.region initialInterval.closedInterval := by
  change (⋃ _ : Unit, h.initialCell.remainder) = _; rw [iUnion_const, SubdivisionCell.remainder,
    show h.initialCell.subdivision.heightUnion = h.initialCell.I.closedInterval from IntervalSubdivision.when_none]; rfl
end InitialAttachment
end
end GeometricTopology.TorusSubdivision

end

end OAI
