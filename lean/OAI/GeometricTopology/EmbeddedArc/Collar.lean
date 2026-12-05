module

public import OAI.GeometricTopology.BallPair.Basic
public import OAI.GeometricTopology.RelativeProduct.Boundary

namespace OAI

@[expose] public section

namespace GeometricTopology

open Set Function Topology TopologicalSpace Metric
open scoped unitInterval

set_option autoImplicit false
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U A : Set X} {V B : Set Y} {n : ℕ} {a b : X}

abbrev timeSet : Set ℝ := Icc 0 1

/-- A coordinatized interval even if time reversed. -/
structure EmbeddedArc (U : Set X) (a b : X) where
  graph : CompactGraph timeSet U
  first : graph.rel 0 a
  last : graph.rel 1 b

namespace EmbeddedArc
variable (p : EmbeddedArc U a b)

include p in
theorem contains_a : a ∈ U := p.graph.mem_target p.first
include p in
theorem contains_b : b ∈ U := p.graph.mem_target p.last
theorem match_a : p.graph.Matches {0} {a} := fun _ _ k => p.graph.injective_iff k p.first
theorem match_b : p.graph.Matches {1} {b} := fun _ _ k => p.graph.injective_iff k p.last

include p in
theorem ne : a ≠ b := fun k => zero_ne_one ((p.graph.injective_iff p.first p.last).mpr k)

def unorderedInterval {u v : ℝ} (d : u ≠ v) : EmbeddedArc (uIcc u v) u v := by
  let i := CompactGraph.ofInjection (show IsCompact timeSet from isCompact_Icc) (AffineMap.lineMap u v)
    (show ContinuousOn _ _ from (show Continuous (AffineMap.lineMap u v : ℝ → ℝ) from by
      change Continuous fun t : ℝ => AffineMap.lineMap u v t; simp only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add]; fun_prop).continuousOn)
    (show AffineMap.lineMap u v '' timeSet = uIcc u v from by
      rw [← segment_eq_uIcc, segment_eq_image_lineMap])
    (AffineMap.lineMap_injective ℝ d).injOn
  exact ⟨i, CompactGraph.ofInjection_iff.mpr ⟨left_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_zero ..⟩,
    CompactGraph.ofInjection_iff.mpr ⟨right_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_one ..⟩⟩

def rev : EmbeddedArc U b a := by
  let q := unorderedInterval (u := 1) (v := 0) one_ne_zero
  have H : uIcc (1 : ℝ) 0 = timeSet := uIcc_of_ge zero_le_one
  let j := q.graph.cast rfl H
  refine ⟨j.trans p.graph, ⟨_, q.first, p.last⟩, ⟨_, q.last, p.first⟩⟩

def unitInterval : EmbeddedArc (univ : Set I) 0 1 := by
  let q := CompactGraph.ofInjection (show IsCompact (univ : Set I) from isCompact_univ)
    Subtype.val continuous_subtype_val.continuousOn (show Subtype.val '' (univ : Set I) = timeSet from by
    change Subtype.val '' (univ : Set ↥timeSet) = _; rw [image_univ, Subtype.range_coe]) Subtype.val_injective.injOn
  exact ⟨q.symm, (show q.rel _ _ from CompactGraph.ofInjection_iff.mpr ⟨mem_univ _, rfl⟩),
    (show q.rel _ _ from CompactGraph.ofInjection_iff.mpr ⟨mem_univ _, rfl⟩)⟩

include p in
theorem intervalPair : BallPair 1 U ({a} ∪ {b}) := by
  apply BallPair.copy (p := p.graph) (A := {0} ∪ {1}) _
    (union_subset (singleton_subset_iff.mpr p.contains_a) (singleton_subset_iff.mpr p.contains_b))
    (p.graph.matchesUnion p.match_a p.match_b)
  · have k : ({0} ∪ {1} : Set ℝ) = frontier timeSet := by ext x; simp [or_comm, timeSet, frontier_Icc]
    rw [k]
    apply BallPair.convex (by simp) (convex_Icc ..) isCompact_Icc
    use 1/2; simp only [interior_Icc]; norm_num

end EmbeddedArc

namespace BallPair

/-- The end plus the whole cylindrical wall is an n-ball (of the same dimension as the end).
Start with the standard model; use the wall as an **external collar** on the end. -/
theorem standard_collar :
    let S := CoordinateSpace n
    BallPair n ((closedUnitBall S ×ˢ {(0 : ℝ)}) ∪ (unitSphereSet S ×ˢ timeSet)) (unitSphereSet S ×ˢ {(1 : ℝ)}) := by
  intro S
  let T : Set ((CoordinateSpace n) × ℝ) := ((closedUnitBall (CoordinateSpace n) ×ˢ {0}) ∪ (unitSphereSet (CoordinateSpace n) ×ˢ timeSet))
  let f (z : CoordinateSpace n × ℝ) := (1 + z.2) • z.1
  have c : Continuous f := (continuous_const.add continuous_snd).smul continuous_fst
  have H (x : CoordinateSpace n) (t : ℝ) (u : x ∈ unitSphereSet (CoordinateSpace n)) (v : t ∈ timeSet) :
      ‖f (x, t)‖ = 1 + t := by
    simp only [f, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u, mul_one]
    exact abs_of_nonneg (add_nonneg zero_le_one v.1)
  have hp (x : CoordinateSpace n) (t : ℝ) (b : (x, t) ∈ T) : t = max (‖f (x, t)‖ - 1) 0 := by
    rcases b with ⟨b, u⟩|⟨b, u⟩
    · obtain rfl : t = 0 := u
      simp [f, mem_closedBall_zero_iff.mp b]
    rw [H _ _ b u]; have i := u.1; simp at i; grind
  have fi : InjOn f T := by
    rintro ⟨x, t⟩ u ⟨y, r⟩ v k
    obtain rfl : t = r := (hp x t u).trans (by rw [k, ← hp _ _ v])
    have a : 0 ≤ t := le_of_le_of_eq (le_max_right ..) (hp x t u).symm
    exact Prod.ext (smul_right_injective (CoordinateSpace n) (ne_of_gt (show 0 < 1 + t by linarith)) k) rfl
  have q : f '' T = closedBall 0 2 := by
    ext u; constructor
    · rintro ⟨⟨x, t⟩, (⟨b, v⟩|⟨b, v⟩), rfl⟩
      · obtain rfl : t = 0 := v
        simpa [f] using (mem_closedBall_zero_iff.mp b).trans (show (1 : ℝ) ≤ 2 by norm_num)
      exact mem_closedBall_zero_iff.mpr ((H _ _ b v) ▸ le_of_le_of_eq
        (add_le_add_right v.2 1) (by norm_num))
    intro h; rcases le_or_gt ‖u‖ 1 with r|r
    · exact ⟨(u, 0), Or.inl ⟨mem_closedBall_zero_iff.mpr r, rfl⟩, by simp [f]⟩
    have hr : ‖u‖ ≠ 0 := (lt_trans zero_lt_one r).ne'
    refine ⟨(‖u‖⁻¹ • u, ‖u‖-1), Or.inr ⟨mem_sphere_zero_iff_norm.mpr ?_, sub_nonneg.mpr r.le, ?_⟩, ?_⟩
    · simp [norm_smul, hr]
    · change ‖u‖ - 1 ≤ 1; have t := mem_closedBall_zero_iff.mp h; linarith
    simp only [f, add_sub_cancel]
    convert! smul_inv_smul₀ hr u using 1
  let p := CompactGraph.ofInjection (show IsCompact T from ( (isCompact_closedBall ..).prod isCompact_singleton).union
    ((isCompact_sphere ..).prod isCompact_Icc)) f c.continuousOn q fi
  refine copy (A := (sphere (0 : CoordinateSpace n) 2)) ?_ ?_ p.symm (p.matchesSymm ?_)
  · rw [show sphere (0 : CoordinateSpace n) 2 = frontier (closedBall 0 2) from (frontier_closedBall _ (by norm_num)).symm]
    apply convex (by simp [CoordinateSpace]) (convex_closedBall ..) (isCompact_closedBall ..)
    rw [interior_closedBall _ (by norm_num)]; exact ⟨0, by simp⟩
  · exact subset_trans (prod_mono Subset.rfl (singleton_subset_iff.mpr (right_mem_Icc.mpr zero_le_one)))
      subset_union_right
  rintro ⟨x, t⟩ y k
  obtain ⟨v, rfl⟩ := CompactGraph.ofInjection_iff.mp (show p.rel _ _ from k)
  constructor
  · rintro ⟨v', r⟩
    obtain rfl : t = 1 := r
    apply mem_sphere_zero_iff_norm.mpr
    rw [H _ _ v' (right_mem_Icc.mpr zero_le_one)]; norm_num
  intro h
  obtain rfl : t = 1 := by rw [hp _ _ v, mem_sphere_zero_iff_norm.mp h]; norm_num
  rcases v with v|v
  · exact absurd v.2 (show ((1 : ℝ) ≠ 0) from one_ne_zero)
  exact ⟨v.1, rfl⟩

/-- End-and-wall generalizes to any cell, with any interval object. -/
theorem attach_collar [T2Space X] (h : BallPair n U A) {a b : Y} (p : EmbeddedArc V a b) :
    BallPair n ((U ×ˢ {a}) ∪ (A ×ˢ V)) (A ×ˢ {b}) := by
  let q : CompactGraph (closedUnitBall (CoordinateSpace n)) U := h.2.choose
  let v := q.prod p.graph
  have d := h.2.choose_spec
  have i := v.matchesUnion (q.matchesTensor p.graph q.matches_all p.match_a)
    (q.matchesTensor p.graph d p.graph.matches_all)
  let k := v.restrict (show (closedUnitBall (CoordinateSpace n) ×ˢ {(0 : ℝ)}) ∪ (unitSphereSet (CoordinateSpace n) ×ˢ timeSet) ⊆ _ from
    union_subset (prod_mono Subset.rfl (singleton_subset_iff.mpr (left_mem_Icc.mpr zero_le_one)))
      (prod_mono sphere_subset_closedBall Subset.rfl))
    (union_subset (prod_mono Subset.rfl (singleton_subset_iff.mpr p.contains_a))
      (prod_mono h.1 Subset.rfl)) i ((isClosed_closedBall.prod isClosed_singleton).union
      (isClosed_sphere.prod isClosed_Icc))
  refine BallPair.copy standard_collar ((prod_mono Subset.rfl (singleton_subset_iff.mpr p.contains_b)).trans
    subset_union_right) k (fun _ _ t => q.matchesTensor p.graph d p.match_b (show v.rel _ _ from t.1))

end BallPair

end
end GeometricTopology

end

end OAI
