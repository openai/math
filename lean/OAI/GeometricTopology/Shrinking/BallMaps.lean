module

public import OAI.GeometricTopology.Shrinking.Approximation

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Metric Filter
set_option autoImplicit false
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {K : Set Y}

/-- Uniform approximation by homeomorphisms, relative to the preimage of K. -/
def ApproximableByHomeomorphisms (f : X → Y) (K : Set Y) : Prop := ∀ ε > 0, ∃ h : X ≃ₜ Y,
  (∀ x, f x ∈ K → h x = f x) ∧ ∀ x, dist (f x) (h x) < ε

theorem ApproximableByHomeomorphisms.mono_fixedSet {f : X → Y}
    (a : ApproximableByHomeomorphisms f K) {S : Set Y} (v : S ⊆ K) :
    ApproximableByHomeomorphisms f S := by
  intro ε h; obtain ⟨b, d, i⟩ := a ε h
  exact ⟨b, fun x f => d x (v f), i⟩

variable [CompactSpace X] [CompactSpace Y] {bX : Set X} {bY : Set Y} {n : ℕ}

omit [MetricSpace Y] [CompactSpace Y] in
theorem singularFibers_id : nonsingletonFibers (id : Y → Y) = ∅ := by ext x; simp [nonsingletonFibers]
def identityQuotient : QuotientWithNullFibers bY bY where
  q := id
  surj := surjective_id
  cont := continuous_id
  boundary_preimage := rfl
  boundary_singleton := by rw [singularFibers_id]; simp
  null_fibers ε h := finite_empty.subset ((big_sub h).trans (subset_of_eq singularFibers_id)) -- define field not def eq binder?
  nowhereDense := by rw [singularFibers_id]; exact isNowhereDense_empty

/-- Relative ball-to-ball theorem out of the diagram shrinking step. The frozen **closed** region
can be much larger than the rim (use e.g. an entire external collar when applying to a compact
wheel). Make *no assumption on the topology of the non-singleton fibers*. Null family means only
finitely many can have diameter ≥ ε for each positive ε. See QuotientWithNullFibers (requires also boundary-to-
boundary conditions and nowhere dense, i.e. even closure of singular values has empty interior).
-/
theorem ball_to_ball (v : BallPair n univ bX) (w : BallPair n univ bY)
    (p : QuotientWithNullFibers bX bY) (c : IsClosed K)
    (t : Disjoint (nonsingletonFibers p.q) K) : ApproximableByHomeomorphisms p.q K := by
  let L := bY ∪ K
  have d : IsClosed L := w.edge_compact.isClosed.union c
  have h : Disjoint L (nonsingletonFibers p.q) := disjoint_sup_left.mpr ⟨p.boundary_singleton, t.symm⟩
  let q := CompactGraph.ofInjection ((d.preimage p.cont).isCompact) p.q p.cont.continuousOn (image_preimage_eq L p.surj)
    (fun x t y b v => Classical.byContradiction (fun e => disjoint_left.mp h (show p.q x ∈ L from t)
      ⟨x, y, rfl, v.symm, e⟩))
  let D : QuotientComparison bX bY bY := {
    left := p
    right := identityQuotient
    fixedSet := L
    inside := subset_union_left
    fixed_closed := d
    regular_frontier_left := h.mono_left d.frontier_subset
    regular_frontier_right := by change Disjoint _ (nonsingletonFibers id); rw [singularFibers_id]; simp
    separateLeft := fun x _ _ => by change x ∉ closure (nonsingletonFibers id); rw [singularFibers_id]; simp
    separateRight := fun x _ h => by change x ∈ nonsingletonFibers id at h; rw [singularFibers_id] at h; exact (notMem_empty x h).elim
    fixedGraph := q
    commutes := fun x y v => (CompactGraph.ofInjection_iff.mp (show q.rel x y from v)).2 }
  intro ε b
  let N := {z : X × Y | dist (p.q z.1) z.2 < ε}
  obtain ⟨r, k, e⟩ := D.approximate_graph w (V := N) (isOpen_lt ((p.cont.comp continuous_fst).dist continuous_snd)
    continuous_const) (fun z v => by
    change dist _ _ < _; rw [show p.q z.1 = z.2 from D.quotient_eq v, dist_self]; exact b) v w
  let f := ((Homeomorph.Set.univ _).symm.trans r.map).trans (Homeomorph.Set.univ _)
  have i (x : X) : r.rel x (f x) := r.graph_map ⟨x, mem_univ _⟩
  exact ⟨f, fun x v => r.unique_right (i x) (k.maps (show q.rel x _ from CompactGraph.ofInjection_iff.mpr
    ⟨Or.inr v, rfl⟩)), fun x => e (show (x, f x) ∈ _ from i x)⟩

end
end GeometricTopology.Shrinking

end

end OAI
