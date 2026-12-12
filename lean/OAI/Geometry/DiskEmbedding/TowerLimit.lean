import OAI.Geometry.DiskEmbedding.StageExtension

/-!
Iterate refinements with decreasing mesh. The model plugs form a null family and the nested
target balls determine the common quotient.
-/

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section
variable {f : FramedRegion→Prop} {p : PartialIdentification f} {U : Set ModelSphere}

structure Tower (p : PartialIdentification f) where
  stage : ℕ → PartialIdentification f
  stage_zero : stage 0 = p
  parent (n) : (stage (n+1)).Index → (stage n).Index
  refines (n) : (stage n).Refines (stage (n+1)) (parent n) (1/(n+1))

namespace Tower

variable (v : Tower p)

abbrev region (n) (i) := (v.stage n).regions i

abbrev targetClosure := closure (⋃ i, (v.stage i).target)

abbrev collapsedSets := ⋃ i, (v.stage i).collapsedSets

abbrev ballLimit := NestedBalls.limit (fun n i => (v.region n i).ball)

lemma nested_balls (n) (i : (v.stage (n+1)).Index) :
    (v.region (n+1) i).ball ⊆ interior (v.region n (v.parent n i)).ball :=
  (v.refines n).nested_balls i |>.trans (interior_mono ((v.region _ _).subset_interior.trans
        interior_subset))

lemma nested_carriers (n) (i : (v.stage (n+1)).Index) :
    (v.region (n+1) i).framedRegion.carrier ⊆ interior
      (v.region n (v.parent n i)).framedRegion.carrier :=
  ((v.region _ _).subset_interior.trans interior_subset).trans ((v.refines n).nested_balls _)

lemma antitone_openRegions : Antitone (fun n => (v.stage n).openRegions) :=
  antitone_nat_of_succ_le (fun n => iUnion_subset
  (fun i => (interior_subset.trans (v.nested_carriers n i)).trans (subset_iUnion (fun i => interior ((v.stage n).regions i).framedRegion.carrier) (v.parent n i))))

lemma height_bound (q) (m : ∀ i, ((v.region 1 i).interval).len ≤ q) (n)
    (i : (v.stage (n+1)).Index) :
    (v.region (n+1) i).interval.len ≤ (3/4)^n*q := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact m i
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact le_trans ((v.refines (n+1)).height_contraction i (v.refines n).has_gaps)
      (mul_le_mul_of_nonneg_left (ih (v.parent _ i)) (by norm_num))

private theorem eventually_of_succ {b : ℕ→ Prop} (p : ∀ᶠ i in atTop, b (i+1)) :
    ∀ᶠ i in atTop, b i := by
  obtain ⟨i, h⟩ := eventually_atTop.mp p
  filter_upwards [eventually_ge_atTop (i+1)] with j x
  rcases j with _|j; omega; exact h _ (by omega)

private theorem eventually_inv_lt (ε : ℝ) (h : 0 < ε) : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ)+1) < ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt tendsto_const_nhds h

lemma ball_mesh (ε) (c : 0 < ε) : ∀ᶠ n in atTop, ∀ i, SmallImage ε id (v.region n i).ball :=
  eventually_of_succ (by
  filter_upwards [eventually_inv_lt ε c] with n p
  exact fun i x z y t => ((v.refines n).mesh i).2 x z y t |>.trans p)

lemma model_mesh (ε : ℝ) (u : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, SmallImage ε id (v.region n i).modelRegion := by
  let A (n) := ⋃ i, (v.stage n).chartDomain i
  have c (n) : IsCompact (A n) :=
    isCompact_iUnion (fun i => ((v.region n i).embedding.compact_solid.prod isCompact_Icc))
  have t : Antitone A :=
    antitone_nat_of_succ_le (fun n => iUnion_subset (fun i => ((v.refines n).nested_domains i).trans
    (subset_iUnion ..)))
  obtain ⟨R, b⟩ := (finite_range (fun i => (v.region 1 i).interval.len)).bddAbove
  have H (i) : (v.region 1 i).interval.len ≤ R := b (mem_range_self i)
  obtain ⟨δ, p, w⟩ :=
    Metric.uniformContinuousOn_iff.mp ((c 0).uniformContinuousOn_of_continuous
        collarMap_openEmbedding.continuous.continuousOn) ε u
  apply eventually_of_succ
  have i : Tendsto (fun n : ℕ => ((3/4)^n)*R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3/4 by norm_num)
        (by norm_num)).mul_const R
  filter_upwards [eventually_inv_lt δ p, i.eventually_lt tendsto_const_nhds p] with n s k i
  let g := v.region (n+1) i
  have b : (v.stage (n+1)).chartDomain i ⊆ A 0 := (subset_iUnion _ i).trans (t (Nat.zero_le _))
  unfold RegionPair.modelRegion; rw [TorusEmbedding.region_eq]
  rintro _ ⟨x, h, rfl⟩ _ ⟨y, m, rfl⟩
  refine w x (b h) y (b m) (show max (dist x.1 y.1) (dist x.2 y.2) < δ from max_lt
    (((v.refines n).mesh i).1 x.1 h.1 y.1 m.1 |>.trans s) ?_)
  have V : dist x.2 y.2 ≤ g.interval.len := by
    rw [Real.dist_eq]; exact abs_le.mpr (by
      have t : x.2 ∈ g.interval.full := h.2
      have w : y.2 ∈ g.interval.full := m.2
      change -(g.interval.right-_) ≤ _ ∧ _ ≤ g.interval.right-_
      exact ⟨by linarith [t.1,w.2], by linarith [t.2,w.1]⟩)
  exact V.trans_lt ((v.height_bound R H n i).trans_lt k)

lemma nestedBalls : NestedBalls (fun n i => (v.region n i).ball) := {
  chartBall n i := (v.region n i).isChartBall
  disjoint n := (v.stage n).disjoint_balls
  nested _i x := ⟨_, v.nested_balls _ x⟩
  shrinks := v.ball_mesh }

theorem compatibleGraphs :
    CompatibleGraphs (fun i => (v.stage i).source) (fun i y => (v.region i y).modelRegion)
    (fun i => (v.stage i).target) (fun i y => (v.region i y).framedRegion.carrier) v.parent
      (fun n => (v.stage n).graph) := by
  have m (n) := v.refines n
  refine ⟨?model, ?brevity, fun n => (m n).extends_graph, fun n => (m n).graph_subset⟩
  case model =>
    refine {
      mono := monotone_nat_of_le_succ ?_
      closed n i := (TorusEmbedding.compact_region _ isCompact_Icc).isClosed
      nested n i := ((m n).nested_regions i).trans RegionPair.remainder_subset
      meets_stage n i := (((v.stage n).compatible i).both_meet).1
      avoids_next n i := (m n).disjoint_source i
      disjoint n := (v.stage n).disjoint_regions
      mesh_tends_to_zero := v.model_mesh }
    intro n x h; obtain ⟨y, h⟩ := (v.stage n).graph.dom.mpr h; exact (v.stage (n+1)).graph.mem_dom ((m n).extends_graph.maps h)
  refine {
    mono := monotone_nat_of_le_succ ?_
    closed n i := (v.region n i).framedRegion.compact.isClosed
    nested n i := (v.nested_carriers _ i).trans interior_subset
    meets_stage n i := (((v.stage n).compatible i).both_meet).2
    avoids_next n i := ((v.stage n).compatible (v.parent n i)).interior_disjoint.symm.mono_right (v.nested_carriers _ i)
    disjoint n := (v.stage n).disjoint_carriers
    mesh_tends_to_zero := fun ε k => ?_ }
  · intro n x h; obtain ⟨y, h⟩ := (v.stage n).graph.ran.mpr h; exact (v.stage (n+1)).graph.mem_ran ((m n).extends_graph.maps h)
  filter_upwards [v.ball_mesh ε k] with n s i
  exact fun x m y t => s i x (interior_subset ((v.region _ _).subset_interior m)) y
    (interior_subset ((v.region _ _).subset_interior t))

lemma targetClosure_diff : v.targetClosure \ p.target ⊆ p.openRegions := by
  have t (x) : ∀ n, x ∈ (v.stage n).target → x ∉ p.target → x ∈ p.openRegions := by
    intro n; induction n with
    | zero => rw [v.stage_zero]; tauto
    | succ n ih =>
      intro h k
      by_cases d : x ∈ (v.stage n).target; exact ih d k
      rw [← v.stage_zero]; exact v.antitone_openRegions (Nat.zero_le _) ((v.refines n).target_diff_subset ⟨h, d⟩)
  intro x u
  rcases subset_of_eq v.compatibleGraphs.symm.closure_eq_union_limit u.1 with i|a
  · obtain ⟨n, nm⟩ := mem_iUnion.mp i; exact t _ n nm u.2
  obtain ⟨i, u⟩ := mem_iUnion.mp (mem_iInter.mp a 1)
  rw [← v.stage_zero]; exact mem_iUnion.mpr ⟨_, v.nested_carriers 0 i u⟩

lemma extends_initial : v.compatibleGraphs.limitGraph.Enlarges p.graph := by
  intro x u; apply v.compatibleGraphs.limit_extends 0; rw [v.stage_zero]; exact u

end Tower

end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication.Tower

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section
variable {f : FramedRegion→Prop} {p : PartialIdentification f} {U : Set ModelSphere}

variable (v : Tower p)

abbrev fiberSet (x : v.collapsedSets) := x.val

lemma initial_subset : p.collapsedSets ⊆ v.collapsedSets := by
  intro t s; exact mem_iUnion.mpr ⟨0, by rw [v.stage_zero]; exact s⟩

private lemma mem_collapsedSets (n) {A} (h : A ∈ (v.stage n).collapsedSets) : A ∈ v.collapsedSets :=
  mem_iUnion.mpr ⟨n, h⟩

lemma monotone_sets : Monotone (fun n => (v.stage n).collapsedSets) :=
  monotone_nat_of_le_succ (fun i => (v.refines i).collapsedSets_mono)

lemma antitone_remainder : Antitone (fun n => (v.stage n).remainder) :=
  antitone_nat_of_succ_le (fun n => iUnion_subset
  (fun i => RegionPair.remainder_subset.trans (((v.refines n).nested_regions i).trans (subset_iUnion (fun i => (v.region n i).remainder) (v.parent n i)))))

private lemma appears_in_region (A) (d : A ∈ v.collapsedSets) (k : ℕ)
    (u : A ∉ (v.stage k).collapsedSets) :
    ∃ n ≥ k, ∃ i, A ⊆ (v.region n i).remainder := by
  classical
  replace d := mem_iUnion.mp d
  generalize m : Nat.find d = n
  have v' : A ∈ (v.stage n).collapsedSets := m ▸ Nat.find_spec d
  have t : k < n := lt_of_not_ge (fun t => u (v.monotone_sets t v'))
  rcases n with _|n; omega
  exact ⟨n, Nat.le_of_lt_succ t, (v.refines n).new_sets_subset A ⟨v', Nat.find_min d (by omega)⟩⟩

lemma subset_remainder (n) (g) (h : g ∈ v.collapsedSets \ (v.stage n).collapsedSets) :
    g ⊆ (v.stage n).remainder := by
  obtain ⟨m, e, i, t⟩ := v.appears_in_region g h.1 _ h.2; exact t.trans ((subset_iUnion (fun i => (v.region m i).remainder) i).trans (v.antitone_remainder e))

lemma subset_initial_remainder {g} (h : g ∈ v.collapsedSets\ p.collapsedSets) :
    g ⊆ p.remainder := by
  rw [← v.stage_zero]; exact v.subset_remainder _ _ ⟨h.1, by rw [v.stage_zero]; exact h.2⟩

private lemma mem_union_fibers (i : v.collapsedSets) (j) (h : j ∈ v.fiberSet i) :
    j∈⋃ i, v.fiberSet i :=
  mem_iUnion.mpr ⟨i, h⟩

theorem nullFamily : NullFamily v.fiberSet := by
  constructor
  · intro i; obtain ⟨b, t⟩ := mem_iUnion.mp i.prop; exact ((v.stage _).compact _ t).isClosed
  · intro i j h; obtain ⟨k, g⟩ := mem_iUnion.mp i.prop; obtain ⟨l, t⟩ := mem_iUnion.mp j.prop
    exact (v.stage (max k l)).disjoint_collapsedSets (v.monotone_sets (le_max_left ..) g)
      (v.monotone_sets (le_max_right ..) t) (mt Subtype.ext h)
  intro ε h; obtain ⟨n, d⟩ := eventually_atTop.mp (v.model_mesh ε h)
  refine (((v.stage n).finite_collapsedSets).preimage Subtype.val_injective.injOn).subset ?_
  intro x l; by_contra e; obtain ⟨j, z, i, t⟩ := v.appears_in_region x.val x.prop n e
  exact l (fun y a x b => d j z i y (RegionPair.remainder_subset (t a)) x
      (RegionPair.remainder_subset (t b)))

private theorem meets_stage (i : v.collapsedSets) :
    ∃ n, ∃ x ∈ v.fiberSet i, x ∈ (v.stage n).source ∧ x ∈ closure
      (closure (⋃ i, v.fiberSet i))ᶜ := by
  obtain ⟨n, m⟩ := mem_iUnion.mp i.prop
  obtain ⟨x, k, u, t⟩ := (v.stage n).witness _ m
  have y := ((v.stage n).compact _ m).isClosed.frontier_subset k
  refine ⟨n, x, y, u, ?_⟩
  let W : Set (Set ModelSphere) := (v.stage n).collapsedSets \ {i.val}
  let A := (v.stage n).remainder ∪ ⋃₀ W
  have c : IsClosed A :=
    (isClosed_iUnion_of_finite (fun i => (RegionPair.compact_remainder
            (g := v.region n i)).isClosed)).union
    (by rw [sUnion_eq_biUnion]; exact ((show W.Finite from (v.stage n).finite_collapsedSets.sdiff).isClosed_biUnion fun i k => ((v.stage n).compact _ k.1).isClosed))
  have l : x ∉ A :=
    fun h => h.elim t (fun ⟨b, p, u⟩ => disjoint_left.mp
        ((v.stage n).disjoint_collapsedSets p.1 m p.2) u y)
  have o : closure (⋃ i, v.fiberSet i) ⊆ i.val ∪ A := by
    refine closure_minimal ?_ ((v.nullFamily.closed i).union c)
    intro z m; obtain ⟨j, t⟩ := mem_iUnion.mp m
    by_cases k : i = j; subst j; exact Or.inl t
    by_cases f : j.val ∈ (v.stage n).collapsedSets
    · exact Or.inr (.inr ⟨_, ⟨f, mt Subtype.ext (Ne.symm k)⟩, t⟩)
    exact Or.inr (.inl ((v.subset_remainder n _ ⟨j.prop, f⟩) t))
  apply mem_closure_iff_nhds.mpr; intro U m
  have k :=
    (show x ∈ closure i.val ∩ closure i.valᶜ from (frontier_eq_closure_inter_closure (s := i.val)) ▸
        k).2
  obtain ⟨x, t, v⟩ := mem_closure_iff_nhds.mp k (Aᶜ∩U) (inter_mem (c.compl_mem_nhds l) m)
  exact ⟨x, t.2, fun g => (o g).elim v t.1⟩

theorem commonQuotientData :
    CommonQuotientData v.fiberSet v.ballLimitᶜ v.compatibleGraphs.limitGraph := by
  apply CompatibleGraphs.commonQuotientData v.compatibleGraphs 4
    (OnePointInversion.manifoldPoint dimension) (OnePointInversion.manifoldPoint dimension)
    v.nullFamily ?_ ?_ ?_ ?_ ?_
    (fun i => (v.stage i).connected_target) (fun n i => (v.region n i).subset_interior.trans interior_subset) v.nestedBalls
  · intro i; obtain ⟨n, t⟩ := mem_iUnion.mp i.prop; exact (v.stage _).shrinkable _ t
  · intro i; obtain ⟨n, t⟩ := mem_iUnion.mp i.prop; exact (v.stage _).nontrivial _ t
  · intro i; obtain ⟨n, x, t, z, w⟩ := v.meets_stage i; exact ⟨x, t, subset_closure (mem_iUnion.mpr ⟨n, z⟩)⟩
  · intro i; obtain ⟨n, x, t, z, w⟩ := v.meets_stage i; exact ⟨x, t, w⟩
  intro i; let p := v.stage i
  refine ⟨⋃₀ p.collapsedSets, ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [sUnion_eq_biUnion]; exact p.finite_collapsedSets.isClosed_biUnion fun i d => (p.compact _ d).isClosed
  · obtain ⟨g, d, u⟩ := h; exact v.mem_union_fibers ⟨_, v.mem_collapsedSets _ d⟩ x u
  by_cases e : x ∈ p.source; exact Or.inl e
  exact Or.inr ((p.exact_cover e).resolve_left h)

theorem exists_tower (p : PartialIdentification f) (h : AdmitsRefinement f) :
    Nonempty (Tower p) := by
  choose a t T using fun (p : PartialIdentification f) (x : ℕ) => p.exists_refinement h _ (show 0 < (1 : ℝ)/(x+1) by positivity)
  let g : ℕ → PartialIdentification f := fun x => Nat.rec p (fun i w => a w i) x
  have k (n) : ∃ L, (g n).Refines (g (n+1)) L (1/(n+1)) := ⟨t (g n) n, T (g n) n⟩
  choose l L using k; exact ⟨⟨g, rfl, l, L⟩⟩

end

end OAI.Geometry.DiskEmbedding.Replication.Tower

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
  OAI.Topology.InvarianceOfDomain.OnePointInversion
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

namespace Bidisk

abbrev closedProd (s t : ℝ) :=
  closedBall (0 : Topology.Cell.Plane) s ×ˢ closedBall (0 : Topology.Cell.Plane) t

abbrev closed (s t : ℝ) : Set ModelSphere := point '' closedProd s t

abbrev openProd (s t : ℝ) := ball (0 : Topology.Cell.Plane) s ×ˢ ball (0 : Topology.Cell.Plane) t

abbrev openSet (s t : ℝ) : Set ModelSphere := point '' openProd s t

@[simp] lemma mem_closed {x : ProductPlane} {s t} :
    point x ∈ closed s t ↔ ‖x.1‖ ≤ s ∧ ‖x.2‖ ≤ t := by
  simp [closed, closedProd]

@[simp] lemma mem_open {x : ProductPlane} {s t} :
    point x ∈ openSet s t ↔ ‖x.1‖ < s ∧ ‖x.2‖ < t := by
  simp [openSet, openProd]

lemma compact (s t : ℝ) : IsCompact (closed s t) :=
  ((isCompact_closedBall ..).prod (isCompact_closedBall ..)).image
  OnePoint.continuous_coe

lemma isOpen_openSet (s t : ℝ) : IsOpen (openSet s t) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball.prod isOpen_ball)

variable {s t : ℝ} (p : 0 < s) (q : 0 < t)

private def scale : ProductPlane ≃ₜ ProductPlane :=
  (Homeomorph.smulOfNeZero s p.ne').prodCongr (Homeomorph.smulOfNeZero t q.ne')

include p q
private lemma image_unitBox : scale p q '' closedBall 0 1 = closedProd s t := by
  ext x; obtain ⟨x, rfl⟩ := (scale p q).surjective x
  rw [(scale p q).injective.mem_set_image, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
      closedProd, mem_prod,
    mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  change _ ↔ ‖s • x.1‖ ≤ s ∧ ‖t • x.2‖ ≤ t
  rw [norm_smul_of_nonneg p.le, norm_smul_of_nonneg q.le]
  apply and_congr <;> constructor <;> intro m <;> nlinarith

private lemma onePoint_image (X : Set ProductPlane) :
    point '' (scale p q '' X) = (scale p q).onePointCongr '' (point '' X) := by
  simp_rw [image_image]; rfl

lemma interior_closed : interior (closed s t) = openSet s t := by
  rw [closed, interior_image _ OnePoint.isOpenEmbedding_coe, closedProd, interior_prod_eq,
      interior_closedBall _ p.ne', interior_closedBall _ q.ne']

private lemma compl_openSet :
    (openSet s t)ᶜ = (scale p q).onePointCongr '' (inversionHomeo ProductPlane ''
        (point '' closedBall 0 1)) := by
  rw [← interior_closed p q, closed, ← image_unitBox p q, onePoint_image,
      ← Homeomorph.image_interior, ← Homeomorph.image_compl,
    interior_image _ OnePoint.isOpenEmbedding_coe, interior_closedBall _ one_ne_zero, image_closedBall _ zero_lt_one, inv_one]

-- One unit ball under an open embedding.
omit p q in
private theorem shrinkable_chartBall (e : ProductPlane→ModelSphere) (h : IsOpenEmbedding e) :
    Shrinkable (e '' closedBall 0 1) := by
  let z : ProductPlane ≃ₜ ProductPlane :=
    Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num : (2 : ℝ) ≠ 0)
  let T : Set (Topology.Cell.Ball ProductPlane) :=
    Subtype.val ⁻¹' closedBall (0 : ProductPlane) (1/2)
  let f := e ∘ z ∘ (Subtype.val : Topology.Cell.Ball ProductPlane→ ProductPlane)
  have u : CompactStarSet T := ⟨(isClosed_closedBall.preimage continuous_subtype_val).isCompact,
    mem_closedBall_self (by norm_num),fun x y t h v=> ?_⟩
  · have t : e '' closedBall 0 1 = f '' T := by
      ext x; constructor
      · rintro ⟨x, h, rfl⟩
        have k : ‖(1/2:ℝ) • x‖≤1/2 := by rw [norm_smul_of_nonneg (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp h]
        refine ⟨⟨(1/2 : ℝ)•x, mem_closedBall_zero_iff.mpr (by linarith)⟩,
            mem_closedBall_zero_iff.mpr k, ?_⟩
        change e ((2 : ℝ)•(1/2 : ℝ)•x) = _; rw [smul_smul]; norm_num
      rintro ⟨x, b, rfl⟩; refine ⟨(2 : ℝ) • x.val, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      rw [norm_smul_of_nonneg (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp (show x.val ∈ _ from b)]
    have d : IsEmbedding f := h.toIsEmbedding.comp (z.isEmbedding.comp IsEmbedding.subtypeVal)
    have v : IsOpen (f '' Topology.Cell.ballBoundaryᶜ) := by
      have p :
          (Subtype.val : Topology.Cell.Ball ProductPlane→ ProductPlane) ''
            (Topology.Cell.ballBoundaryᶜ : Set (Topology.Cell.Ball ProductPlane)) = ball 0 1 := by
        ext x; constructor
        · rintro ⟨x, b, rfl⟩; exact mem_ball_zero_iff.mpr ((Topology.Cell.not_mem_ballBoundary_iff _).mp b)
        intro b; exact ⟨⟨x, ball_subset_closedBall b⟩, (Topology.Cell.not_mem_ballBoundary_iff _).mpr (mem_ball_zero_iff.mp b), rfl⟩
      unfold f; rw [image_comp, image_comp, p]; exact h.isOpenMap _ (z.isOpenMap _ isOpen_ball)
    have o : T ⊆ Topology.Cell.ballBoundaryᶜ :=
      fun x t => (Topology.Cell.not_mem_ballBoundary_iff _).mpr
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp t) (by norm_num))
    rw [t]; exact (Collapsible.image d u.compact ⟨_, u.center_mem⟩ o v (u.collapsible o)).shrinkable
  · apply mem_closedBall_zero_iff.mpr; rw [← v, norm_smul_of_nonneg t.prop.1]
    apply le_trans _ (mem_closedBall_zero_iff.mp (show x.val ∈ _ from h))
    simpa using mul_le_mul_of_nonneg_right t.prop.2 (norm_nonneg x.val)

lemma shrinkable_closed : Shrinkable (closed s t) := by
  rw [closed, ← image_unitBox p q, ← image_comp]; exact shrinkable_chartBall _ (OnePoint.isOpenEmbedding_coe.comp (scale p q).isOpenEmbedding)

lemma shrinkable_compl : Shrinkable (openSet s t)ᶜ := by
  rw [compl_openSet p q, ← image_comp, ← image_comp]; exact shrinkable_chartBall _ (((scale p q).onePointCongr.isOpenEmbedding.comp
    (inversionHomeo ProductPlane).isOpenEmbedding).comp OnePoint.isOpenEmbedding_coe)

end Bidisk
end

end OAI.Geometry.DiskEmbedding.Replication
