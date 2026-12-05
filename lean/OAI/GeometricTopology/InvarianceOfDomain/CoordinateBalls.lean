module

public import OAI.GeometricTopology.InvarianceOfDomain.Annulus
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

namespace OAI

@[expose] public section

namespace GeometricTopology.InvarianceOfDomain
open Function Set Topology TopologicalSpace Metric Filter
set_option autoImplicit false
noncomputable section

variable {X : Type} [TopologicalSpace X] {A U : Set X} {ι : Type*} {n : ℕ}

theorem inside_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) {f : X → Y}
    (p : IsOpenEmbedding f) : interior (f '' S) = f '' interior S := by
  apply subset_antisymm _ (p.isOpenMap.image_interior_subset _)
  intro x h; obtain ⟨x, k, rfl⟩ := interior_subset h
  refine mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr ?_); rw [← preimage_image_eq S p.injective]
  exact p.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)

/-- Tame cell in X with open collar in the chart. -/
def CoordinateBall (n : ℕ) (A : Set X) : Prop := ∃ e : CoordinateSpace n → X, IsOpenEmbedding e ∧
  A = e '' Metric.closedBall 0 1

namespace CoordinateBall

theorem coordinateBall_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (d : Module.finrank ℝ E = n) {e : E → X} (k : IsOpenEmbedding e) (x : E) {r : ℝ} (p : 0<r) :
    CoordinateBall n (e '' closedBall x r) := by
  let f := (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E = Module.finrank ℝ (CoordinateSpace n) from
    d.trans (by simp [CoordinateSpace]))).toHomeomorph
  let T := closedBall x r
  -- convex image argument
  have h (C : Set E) [Nonempty C] (hC : Convex ℝ C) : Convex ℝ (f '' C) :=
    hC.linear_image (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E = Module.finrank ℝ (CoordinateSpace n) from
      d.trans (by simp [CoordinateSpace])) : E →ₗ[ℝ] CoordinateSpace n)
  have b : x ∈ interior T := by rw [interior_closedBall x p.ne']; exact mem_ball_self p
  have : Nonempty ↥T := (nonempty_coe_sort.mpr ⟨x, interior_subset b⟩)
  have a := (isCompact_closedBall x r).image f.continuous
  obtain ⟨m,-, v,-⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (h T (convex_closedBall ..)) (by rw [← Homeomorph.image_interior]; exact ⟨f x, mem_image_of_mem _ b⟩)
    a.isBounded
  rw [a.isClosed.closure_eq] at v
  let j := f.trans m
  refine ⟨e ∘ j.symm, k.comp j.symm.isOpenEmbedding, ?_⟩
  rw [← v, show m '' (f '' T) = j '' T from (image_comp ..).symm]
  rw [image_comp, j.image_symm, preimage_image_eq _ j.injective]

variable (p : CoordinateBall n A)
include p

theorem compact : IsCompact A :=
    p.choose_spec.2 ▸ ((isCompact_closedBall ..).image p.choose_spec.1.continuous)

theorem simplyConnected_interior : IsSimplyConnected (interior A) := by
  obtain ⟨f, h, rfl⟩ := p
  rw [inside_map _ h, interior_closedBall _ one_ne_zero]
  apply h.toIsEmbedding.isSimplyConnected_image.mpr
  let _ := (convex_ball (0 : CoordinateSpace n) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  unfold IsSimplyConnected; infer_instance

end CoordinateBall

-- extending HomotopySphere.simplyConnected_of_union to chosen room buttons
namespace CoordinateBall
variable [T2Space X] [LocallyPathConnectedSpace X]

omit [T2Space X] [LocallyPathConnectedSpace X] in
lemma simplyConnected_subtype_iff {S : Set X} (p : S ⊆ U) : IsSimplyConnected
    ((Subtype.val : U → X) ⁻¹' S) ↔ IsSimplyConnected S := by
  rw [← (show IsEmbedding (Subtype.val : U → X) from IsEmbedding.subtypeVal).isSimplyConnected_image,
    image_preimage_eq_of_subset (show S ⊆ range Subtype.val from by simpa using p)]

theorem simplyConnected_diff (t : CoordinateBall 4 A) (p : IsSimplyConnected U) (o : IsOpen U)
    (i : A ⊆ U) :
    IsSimplyConnected (U \ A) := by
  obtain ⟨f, k, e⟩ := t
  have H : IsClosed A := (show IsCompact A from by rw [e]; exact (isCompact_closedBall ..).image k.continuous).isClosed
  obtain ⟨δ, δp, w⟩ := (isCompact_closedBall (0 : CoordinateSpace 4) 1).exists_thickening_subset_open
    (o.preimage k.continuous) (image_subset_iff.mp (subset_trans (subset_of_eq e.symm) i))
  rw [thickening_closedBall δp zero_le_one] at w
  let V := f '' ball (0 : CoordinateSpace 4) (δ+1)
  have v : V ⊆ U := image_subset_iff.mpr w
  let _ := o.locallyPathConnectedSpace
  let _ := p.simplyConnectedSpace
  have a : A ⊆ V := by
    rw [e]; exact image_mono (closedBall_subset_ball (by linarith))
  have tst : IsSimplyConnected V := k.toIsEmbedding.isSimplyConnected_image.2 (by
    have := (convex_ball (0 : CoordinateSpace 4) (δ+1)).contractibleSpace (nonempty_ball.mpr (by linarith))
    unfold IsSimplyConnected; infer_instance)
  let u : Set U := Subtype.val ⁻¹' (U \ A)
  let w' : Set U := Subtype.val ⁻¹' V
  have : SimplyConnectedSpace w' := (simplyConnected_subtype_iff v).mpr tst
  have : SimplyConnectedSpace ↥(u ∩ w') := by
    change IsSimplyConnected _; rw [← show Subtype.val ⁻¹' ((U \ A) ∩ V) = u ∩ w' from preimage_inter,
      simplyConnected_subtype_iff (inter_subset_right.trans v), show ((U \ A) ∩ V) = V \ A from ?_]
    · rw [e, ← image_sdiff k.injective]; exact k.toIsEmbedding.isSimplyConnected_image.mpr
        (simple_annulus (by simp [CoordinateSpace]) zero_le_one (by linarith))
    exact Set.ext fun x => ⟨fun p => ⟨p.2, p.1.2⟩, fun p => ⟨⟨v p.1, p.2⟩, p.1⟩⟩
  refine (simplyConnected_subtype_iff (show U\A ⊆ U from sdiff_subset)).mp (AlgebraicTopology.HomotopySphere.simplyConnected_of_union (U := u) (V := w')
    ((o.sdiff H).preimage continuous_subtype_val)
    ((k.isOpenMap _ isOpen_ball).preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => ?_))
  by_cases v : y.val ∈ A; exact Or.inr (a v); exact Or.inl ⟨y.prop, v⟩

theorem remove_finite (p : IsSimplyConnected U) (o : IsOpen U) {c : ι → Set X}
    (z : ∀ i, CoordinateBall 4 (c i)) (h : Pairwise (Disjoint on c)) (d : ∀ i, c i ⊆ U ∨ Disjoint (c i) U) (I : Set ι) (w : I.Finite) :
    IsSimplyConnected (U \ ⋃ i ∈ I, c i) := by
  induction I, w using Set.Finite.induction_on with
  | empty => simpa
  | @insert u s k m a =>
    let C := ⋃ i ∈ s, c i
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    rcases d u with t|t
    · apply (z u).simplyConnected_diff a (o.sdiff (m.isClosed_biUnion (fun i _ => (z i).compact.isClosed)))
      intro x v; refine ⟨t v, fun t => ?_⟩
      obtain ⟨j, g, w⟩ := mem_iUnion₂.mp t
      exact disjoint_left.mp (h (show u ≠ j by rintro rfl; contradiction)) v w
    rwa [sdiff_eq_left.mpr (t.symm.mono_left sdiff_subset)]

end CoordinateBall
end
end GeometricTopology.InvarianceOfDomain

end

end OAI
