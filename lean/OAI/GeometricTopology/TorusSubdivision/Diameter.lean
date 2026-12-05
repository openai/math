module

public import OAI.GeometricTopology.TorusSubdivision.LimitSystem

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision.RefinementSystem
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section
variable {f : AttachingRegion → Prop} {p : SubdivisionStage f} {U : Set CompactifiedSpace}

variable (v : RefinementSystem p)
abbrev collapseSet (x : v.collapseFamily) := x.val
lemma initial_subset : p.collapseSets ⊆ v.collapseFamily := by
  intro t s; exact mem_iUnion.mpr ⟨0, by rw [v.initial]; exact s⟩

lemma mem_collapseFamily (n) {A} (h : A ∈ (v.stage n).collapseSets) : A ∈ v.collapseFamily :=
    mem_iUnion.mpr ⟨n, h⟩
lemma collapseSets_monotone : Monotone (fun n => (v.stage n).collapseSets) :=
    monotone_nat_of_le_succ (fun i => (v.refines i).collapse_mono)
lemma remainders_antitone : Antitone (fun n => (v.stage n).remainingBands) :=
    antitone_nat_of_succ_le (fun n => iUnion_subset
  (fun i => SubdivisionCell.remainder_subset.trans (((v.refines n).bands_nested i).trans (subset_iUnion (fun i => (v.cell n i).remainder) (v.parent n i)))))

lemma first (A) (d : A ∈ v.collapseFamily) (k : ℕ) (u : A ∉ (v.stage k).collapseSets) :
    ∃ n ≥ k, ∃ i, A ⊆ (v.cell n i).remainder := by
  classical
  replace d := mem_iUnion.mp d
  generalize m : Nat.find d = n
  have v' : A ∈ (v.stage n).collapseSets := m ▸ Nat.find_spec d
  have t : k<n := lt_of_not_ge (fun t => u (v.collapseSets_monotone t v'))
  rcases n with _|n; omega
  exact ⟨n, Nat.le_of_lt_succ t, (v.refines n).new_collapseSet A ⟨v', Nat.find_min d (by omega)⟩⟩
lemma subset_remainingBands (n) (g) (h : g ∈ v.collapseFamily \ (v.stage n).collapseSets) : g ⊆
    (v.stage n).remainingBands := by
  obtain ⟨m, e, i, t⟩ := v.first g h.1 _ h.2; exact t.trans ((subset_iUnion (fun i => (v.cell m i).remainder) i).trans (v.remainders_antitone e))
lemma subset_initial_remainder {g} (h : g ∈ v.collapseFamily\ p.collapseSets) :
    g ⊆ p.remainingBands := by
  rw [← v.initial]; exact v.subset_remainingBands _ _ ⟨h.1, by rw [v.initial]; exact h.2⟩
lemma from_body (i : v.collapseFamily) (j) (h : j ∈ v.collapseSet i) :
    j ∈⋃ i, v.collapseSet i := mem_iUnion.mpr ⟨i, h⟩

theorem nullDecomposition : NullDecomposition v.collapseSet := by
  constructor
  · intro i; obtain ⟨b, t⟩ := mem_iUnion.mp i.prop; exact ((v.stage _).compact_collapseSets _ t).isClosed
  · intro i j h; obtain ⟨k, g⟩ := mem_iUnion.mp i.prop; obtain ⟨l, t⟩ := mem_iUnion.mp j.prop
    exact (v.stage (max k l)).disjoint_collapseSets (v.collapseSets_monotone (le_max_left ..) g) (v.collapseSets_monotone (le_max_right ..) t) (mt Subtype.ext h)
  intro ε h; obtain ⟨n, d⟩ := eventually_atTop.mp (v.model_mesh ε h)
  refine (((v.stage n).finite_collapseSets).preimage Subtype.val_injective.injOn).subset ?_
  intro x l; by_contra e; obtain ⟨j, z, i, t⟩ := v.first x.val x.prop n e
  exact l (fun y a x b => d j z i y (SubdivisionCell.remainder_subset (t a)) x (SubdivisionCell.remainder_subset (t b)))

theorem peek_wire (i : v.collapseFamily) : ∃ n, ∃ x ∈ v.collapseSet i, x ∈
    (v.stage n).modelSet ∧ x ∈ closure (closure (⋃ i, v.collapseSet i))ᶜ := by
  obtain ⟨n, m⟩ := mem_iUnion.mp i.prop
  obtain ⟨x, k, u, t⟩ := (v.stage n).witness _ m
  have y := ((v.stage n).compact_collapseSets _ m).isClosed.frontier_subset k
  refine ⟨n, x, y, u,?_⟩
  let W : Set (Set CompactifiedSpace) := (v.stage n).collapseSets \ {i.val}
  let A := (v.stage n).remainingBands ∪ ⋃₀ W
  have c : IsClosed A := (isClosed_iUnion_of_finite (fun i => (SubdivisionCell.rest_compact (g := v.cell n i)).isClosed)).union
    (by rw [sUnion_eq_biUnion]; exact ((show W.Finite from (v.stage n).finite_collapseSets.sdiff).isClosed_biUnion fun i k => ((v.stage n).compact_collapseSets _ k.1).isClosed))
  have l : x ∉ A := fun h => h.elim t (fun ⟨b, p, u⟩ => disjoint_left.mp ((v.stage n).disjoint_collapseSets p.1 m p.2) u y)
  have o : closure (⋃ i, v.collapseSet i) ⊆ i.val ∪ A := by
    refine closure_minimal ?_ ((v.nullDecomposition.closed i).union c)
    intro z m; obtain ⟨j, t⟩ := mem_iUnion.mp m
    by_cases k : i = j; subst j; exact Or.inl t
    by_cases f : j.val ∈ (v.stage n).collapseSets
    · exact Or.inr (.inr ⟨_, ⟨f, mt Subtype.ext (Ne.symm k)⟩, t⟩)
    exact Or.inr (.inl ((v.subset_remainingBands n _ ⟨j.prop, f⟩) t))
  apply mem_closure_iff_nhds.mpr; intro U m
  have k := (show x ∈ closure i.val ∩ closure i.valᶜ from (frontier_eq_closure_inter_closure (s := i.val)) ▸ k).2
  obtain ⟨x, t, v⟩ := mem_closure_iff_nhds.mp k (Aᶜ ∩ U) (inter_mem (c.compl_mem_nhds l) m)
  exact ⟨x, t.2, fun g => (o g).elim v t.1⟩

theorem approximationData :
    ApproximationData v.collapseSet v.ballLimitᶜ v.compatibleRefinements.limitGraph := by
  apply CompatibleRefinements.limit_approximationData v.compatibleRefinements 4 (Point.euclideanAt finrank_planeProduct) (Point.euclideanAt finrank_planeProduct) v.nullDecomposition ?_ ?_ ?_ ?_ ?_
    (fun i => (v.stage i).connected) (fun n i => (v.cell n i).region_subset.trans interior_subset) v.nestedBalls
  · intro i; obtain ⟨n, t⟩ := mem_iUnion.mp i.prop; exact (v.stage _).shrinkable _ t
  · intro i; obtain ⟨n, t⟩ := mem_iUnion.mp i.prop; exact (v.stage _).nontrivial _ t
  · intro i; obtain ⟨n, x, t, z, w⟩ := v.peek_wire i; exact ⟨x, t, subset_closure (mem_iUnion.mpr ⟨n, z⟩)⟩
  · intro i; obtain ⟨n, x, t, z, w⟩ := v.peek_wire i; exact ⟨x, t, w⟩
  intro i; let p := v.stage i
  refine ⟨⋃₀ p.collapseSets, ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [sUnion_eq_biUnion]; exact p.finite_collapseSets.isClosed_biUnion fun i d => (p.compact_collapseSets _ d).isClosed
  · obtain ⟨g, d, u⟩ := h; exact v.from_body ⟨_, v.mem_collapseFamily _ d⟩ x u
  by_cases e : x ∈ p.modelSet; exact Or.inl e
  exact Or.inr ((p.exact_cover e).resolve_left h)

theorem have_tableau (p : SubdivisionStage f) (h : Refinable f) : Nonempty (RefinementSystem p) := by
  choose a t T using fun (p : SubdivisionStage f) (x : ℕ) => p.exists_refinement h _ (show 0< (1 : ℝ)/(x+1) by positivity)
  let g : ℕ → SubdivisionStage f := fun x => Nat.rec p (fun i w => a w i) x
  have k (n) : ∃ L, (g n).Refinement (g (n+1)) L (1/(n+1)) := ⟨t (g n) n, T (g n) n⟩
  choose l L using k; exact ⟨⟨g, rfl, l, L⟩⟩

end
end GeometricTopology.TorusSubdivision.RefinementSystem

end

end OAI
