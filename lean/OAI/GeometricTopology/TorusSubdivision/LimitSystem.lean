module

public import OAI.GeometricTopology.TorusSubdivision.Iteration

/-! The limiting graph of compatible stages identifies the two nested decompositions. -/

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section
variable {f : AttachingRegion → Prop} {p : SubdivisionStage f} {U : Set CompactifiedSpace}

/-- An itinerary of arbitrarily many windy levels. -/
structure RefinementSystem (p : SubdivisionStage f) where
  stage : ℕ → SubdivisionStage f
  initial : stage 0 = p
  parent (n) : (stage (n+1)).Index → (stage n).Index
  refines (n) : (stage n).Refinement (stage (n+1)) (parent n) (1/(n+1))

namespace RefinementSystem

variable (v : RefinementSystem p)
abbrev cell (n) (i) := (v.stage n).cells i
abbrev modelLimit := closure (⋃ i, (v.stage i).modelSet)
abbrev ambientLimit := closure (⋃ i, (v.stage i).ambientSet)
abbrev collapseFamily := ⋃ i, (v.stage i).collapseSets
abbrev ballLimit := NestedBalls.limit (fun n i => (v.cell n i).ball)
lemma balls_nested (n) (i : (v.stage (n+1)).Index) : (v.cell (n+1) i).ball ⊆ interior
    (v.cell n (v.parent n i)).ball :=
  (v.refines n).balls_nested i |>.trans (interior_mono ((v.cell _ _).region_subset.trans interior_subset))
lemma regions_nested (n) (i : (v.stage (n+1)).Index) :
    (v.cell (n+1) i).region.carrier ⊆ interior (v.cell n (v.parent n i)).region.carrier :=
  ((v.cell _ _).region_subset.trans interior_subset).trans ((v.refines n).balls_nested _)

lemma interiors_antitone : Antitone (fun n => (v.stage n).regionInteriors) :=
    antitone_nat_of_succ_le (fun n => iUnion_subset
  (fun i => (interior_subset.trans (v.regions_nested n i)).trans (subset_iUnion (fun i => interior ((v.stage n).cells i).region.carrier) (v.parent n i))))

lemma geometric_height_bound (q) (m : ∀ i, ((v.cell 1 i).I).length ≤ q) (n)
    (i : (v.stage (n+1)).Index) :
    (v.cell (n+1) i).I.length ≤ (3/4)^n*q := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact m i
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact le_trans ((v.refines (n+1)).height_bound i (v.refines n).split)
      (mul_le_mul_of_nonneg_left (ih (v.parent _ i)) (by norm_num))

theorem small {b : ℕ→ Prop} (p : ∀ᶠ i in atTop,b (i+1)) : ∀ᶠ i in atTop,b i := by
  obtain ⟨i, h⟩ := eventually_atTop.mp p
  filter_upwards [eventually_ge_atTop (i+1)] with j x
  rcases j with _|j; omega; exact h _ (by omega)
theorem eventually_reciprocal_lt (ε:ℝ) (h : 0<ε) : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ)+1)< ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt tendsto_const_nhds h
lemma finite_mesh (ε) (c:0<ε) : ∀ᶠ n in atTop,∀ i,HasSmallImage ε id (v.cell n i).ball := small (by
  filter_upwards [eventually_reciprocal_lt ε c] with n p
  exact fun i x z y t => ((v.refines n).mesh i).2 x z y t |>.trans p)

lemma model_mesh (ε : ℝ) (u : 0<ε) : ∀ᶠ n in atTop, ∀ i, HasSmallImage ε id
    (v.cell n i).wholeBand := by
  let A (n) := ⋃ i, (v.stage n).domainBand i
  have c (n) : IsCompact (A n) := isCompact_iUnion (fun i => ((v.cell n i).chart.solidImage_compact.prod isCompact_Icc))
  have t : Antitone A := antitone_nat_of_succ_le (fun n => iUnion_subset (fun i => ((v.refines n).band_subset i).trans
    (subset_iUnion ..)))
  obtain ⟨R, b⟩ := (finite_range (fun i => (v.cell 1 i).I.length)).bddAbove
  have H (i) : (v.cell 1 i).I.length ≤ R := b (mem_range_self i)
  obtain ⟨δ, p, w⟩ := Metric.uniformContinuousOn_iff.mp ((c 0).uniformContinuousOn_of_continuous isOpenEmbedding_bandEmbedding.continuous.continuousOn) ε u
  apply small
  have i : Tendsto (fun n : ℕ => ((3/4)^n)*R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num)).mul_const R
  filter_upwards [eventually_reciprocal_lt δ p, i.eventually_lt tendsto_const_nhds p] with n s k i
  let g := v.cell (n+1) i
  have b : (v.stage (n+1)).domainBand i ⊆ A 0 := (subset_iUnion _ i).trans (t (Nat.zero_le _))
  unfold SubdivisionCell.wholeBand; rw [TorusChart.region_eq]
  rintro _ ⟨x, h, rfl⟩ _ ⟨y, m, rfl⟩
  refine w x (b h) y (b m) (show max (dist x.1 y.1) (dist x.2 y.2)<δ from max_lt
    (((v.refines n).mesh i).1 x.1 h.1 y.1 m.1 |>.trans s) ?_)
  have V : dist x.2 y.2 ≤ g.I.length := by
    rw [Real.dist_eq]; exact abs_le.mpr (by
      have t : x.2 ∈ g.I.closedInterval := h.2
      have w : y.2 ∈ g.I.closedInterval := m.2
      change -(g.I.z-_) ≤ _ ∧ _ ≤ g.I.z-_
      exact ⟨by linarith [t.1, w.2], by linarith [t.2, w.1]⟩)
  exact V.trans_lt ((v.geometric_height_bound R H n i).trans_lt k)

lemma nestedBalls : NestedBalls (fun n i => (v.cell n i).ball) := {
  coordinateBalls n i := (v.cell n i).coordinateBall
  disjoint n := (v.stage n).disjoint_balls
  nested _i x := ⟨_, v.balls_nested _ x⟩
  shrinks := v.finite_mesh }

theorem compatibleRefinements : CompatibleRefinements (fun i => (v.stage i).modelSet)
    (fun i y => (v.cell i y).wholeBand)
    (fun i => (v.stage i).ambientSet) (fun i y => (v.cell i y).region.carrier) v.parent (fun n => (v.stage n).identification) := by
  have m (n) := v.refines n
  refine ⟨?model,?brevity, fun n => (m n).extends_graph, fun n => (m n).graph_subset⟩
  case model =>
    refine {
      monotone := monotone_nat_of_le_succ ?_
      closed n i := (TorusChart.compact_region _ isCompact_Icc).isClosed
      nested n i := ((m n).bands_nested i).trans SubdivisionCell.remainder_subset
      meets_stage n i := (((v.stage n).compatible i).intersects_both).1
      avoids_previous n i := (m n).disjoint_old i
      disjoint n := (v.stage n).disjoint_models
      shrink := v.model_mesh }
    intro n x h; obtain ⟨y, h⟩ := (v.stage n).identification.source_iff.mpr h; exact (v.stage (n+1)).identification.mem_source ((m n).extends_graph.maps h)
  refine {
    monotone := monotone_nat_of_le_succ ?_
    closed n i := (v.cell n i).region.compact.isClosed
    nested n i := (v.regions_nested _ i).trans interior_subset
    meets_stage n i := (((v.stage n).compatible i).intersects_both).2
    avoids_previous n i := ((v.stage n).compatible (v.parent n i)).interior_disjoint.symm.mono_right (v.regions_nested _ i)
    disjoint n := (v.stage n).regions_disjoint
    shrink := fun ε k => ?_ }
  · intro n x h; obtain ⟨y, h⟩ := (v.stage n).identification.target_iff.mpr h; exact (v.stage (n+1)).identification.mem_target ((m n).extends_graph.maps h)
  filter_upwards [v.finite_mesh ε k] with n s i
  exact fun x m y t => s i x (interior_subset ((v.cell _ _).region_subset m)) y (interior_subset ((v.cell _ _).region_subset t))

lemma ambient_extension_subset : v.ambientLimit \ p.ambientSet ⊆ p.regionInteriors := by
  have t (x) : ∀ n, x ∈ (v.stage n).ambientSet → x ∉ p.ambientSet → x ∈ p.regionInteriors := by
    intro n; induction n with
    | zero => rw [v.initial]; tauto
    | succ n ih =>
      intro h k
      by_cases d : x ∈ (v.stage n).ambientSet; exact ih d k
      rw [← v.initial]; exact v.interiors_antitone (Nat.zero_le _) ((v.refines n).new_region ⟨h, d⟩)
  intro x u
  rcases subset_of_eq v.compatibleRefinements.reverse.closure_union_eq u.1 with i|a
  · obtain ⟨n, nm⟩ := mem_iUnion.mp i; exact t _ n nm u.2
  obtain ⟨i, u⟩ := mem_iUnion.mp (mem_iInter.mp a 1)
  rw [← v.initial]; exact mem_iUnion.mpr ⟨_, v.regions_nested 0 i u⟩

lemma extends_initialIdentification :
    v.compatibleRefinements.limitGraph.Enlarges p.identification := by
  intro x u; apply v.compatibleRefinements.extends_each 0; rw [v.initial]; exact u

end RefinementSystem
end
end GeometricTopology.TorusSubdivision

end

end OAI
