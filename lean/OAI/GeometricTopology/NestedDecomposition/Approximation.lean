module

public import OAI.GeometricTopology.NestedDecomposition.Refinement

namespace OAI

@[expose] public section

namespace GeometricTopology.NestedDecomposition
open Set Function Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain
set_option autoImplicit false
noncomputable section
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {D : ℕ → Type} [∀ n, Finite (D n)] {L : ∀ n, D (n+1) → D n}

namespace CompatibleRefinements
variable {c : ∀ n, D n → Set X} {d B : ∀ n, D n → Set Y} {s : ℕ → Set X} {v : ℕ → Set Y} {p : ∀ n, CompactGraph (s n) (v n)}
    (t : CompatibleRefinements s c v d L p)
include t

/-- Evaluate the completed itinerary. -/
theorem limit_approximationData [LocallyPathConnectedSpace Y] (n : ℕ)
    (x : ∀ x : X, EuclideanAt n x) (y : ∀ y : Y, EuclideanAt n y)
    {ι : Type*} {A : ι → Set X} (q : NullDecomposition A) (h : ∀ i, Shrinkable (A i)) (u : ∀ i, (A i).Nontrivial)
    (tview : ∀ i, (A i ∩ closure (⋃ i, s i)).Nonempty) (test : ∀ i, (A i ∩ closure (closure (⋃ i, A i))ᶜ).Nonempty)
    (find : ∀ i, ∃ S : Set X, IsClosed S ∧ S ⊆ ⋃ i, A i ∧ Sᶜ ⊆ s i ∪ ⋃ j, c i j)
    (conn : ∀ i, IsConnected (v i)) (U : ∀ n i, d n i ⊆ B n i) (r : NestedBalls B) :
    ApproximationData A (NestedBalls.limit B)ᶜ t.limitGraph := by
  let G := closure (⋃ i, s i); let V := closure (⋃ i, v i); let W := (NestedBalls.limit B)ᶜ
  have e := t.ambient.limit_eq U r
  have P (x : X) (m : x ∉ ⋃ i, A i) (l : x ∉ NestedBalls.limit c) : x ∈ interior G := by
    unfold NestedBalls.limit at l; rw [mem_iInter] at l; push Not at l
    obtain ⟨z, k⟩ := l; obtain ⟨S, v, d, a⟩ := find z
    rw [mem_interior_iff_mem_nhds]; filter_upwards [v.compl_mem_nhds (notMem_subset d m),
      (isClosed_iUnion_of_finite (t.model.closed z)).compl_mem_nhds k] with y v s
    exact subset_closure (mem_iUnion.mpr ⟨z, (a v).resolve_right s⟩)
  have m : NestedBalls.limit B ⊆ V := e ▸ t.ambient.limit_subset_closure
  have D : (⋃ i, v i) = V ∩ W := by
    rw [show V = _ from t.reverse.closure_union_eq, union_inter_distrib_right, show W = (NestedBalls.limit B)ᶜ from rfl,← e, inter_compl_self, union_empty]
    exact (inter_eq_self_of_subset_left (fun x h => disjoint_left.mp t.ambient.disjoint_limit h)).symm
  · refine ⟨r.isClosed_limit.isOpen_compl, compl_subset_compl.mpr m, q, h, u,
      fun x H => Classical.byContradiction (fun t' => ?_), tview, test, fun a b h k => ?_,?_, r.exists_preconnected_neighborhood m ?_⟩
    · exact H (interior_subset (P x t' (notMem_subset t.model.limit_subset_closure H)))
    · by_contra i
      apply k.1.2 (mem_interior_of_embedding (x a) (y b) _ h (P a i _))
      exact fun v => k.2 (e ▸ (t.matches_limits h).1 v)
    · have i : IsConnected (⋃ i, v i) := IsConnected.iUnion_of_chain conn (fun n => (conn n).1.imp
        (fun x v => ⟨v, t.ambient.monotone (Nat.le_add_right n 1) v⟩))
      rw [D] at i
      obtain ⟨x, u, w⟩ := i.nonempty
      refine ⟨⟨⟨x, w⟩, u⟩, (IsEmbedding.subtypeVal.isPreconnected_image).mp ?_⟩
      rw [image_preimage_eq_inter_range, Subtype.range_val]; exact i.isPreconnected
    · rw [← show (⋃ i, v i) = V \ NestedBalls.limit B from D]
end CompatibleRefinements
end
end GeometricTopology.NestedDecomposition

end

end OAI
