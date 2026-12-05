module

public import OAI.GeometricTopology.Shrinking.RadialCompression

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {bX : Set X} {bY : Set Y} {bZ U S : Set Z} {c : Z}

omit [CompactSpace X] [CompactSpace Z] in
lemma QuotientWithNullFibers.at_rim (p : QuotientWithNullFibers bX bZ) (x : X) :
    p.q x ∈ bZ ↔ x ∈ bX := by
  change x ∈ p.q ⁻¹' bZ ↔ _; rw [p.boundary_preimage]

omit [CompactSpace Z] in
lemma NestedCompression.in_broad (s : NestedCompression bZ S U c) (z : Z) : s.τ z ∈ s.outerClosed :=
  subset_of_eq s.range_compression (mem_range_self _)
omit [CompactSpace Z] in
lemma NestedCompression.mem_outer_iff (s : NestedCompression bZ S U c) (z : Z) :
    s.τ z ∈ s.outerOpen ↔ z ∉ bZ := by
  change z ∈ s.τ ⁻¹' s.outerOpen ↔ _; rw [s.preimage_outerOpen]; rfl

omit [CompactSpace Z] in
theorem thin_union (a b : Set Z) (h : IsNowhereDense a) (g : IsNowhereDense b) :
    IsNowhereDense (a ∪ b) := by
  apply interior_eq_empty_iff_dense_compl.mpr; rw [closure_union, compl_union]
  exact Dense.inter_of_isOpen_left (interior_eq_empty_iff_dense_compl.mp h)
    (interior_eq_empty_iff_dense_compl.mp g) isClosed_closure.isOpen_compl

namespace NestedCompression
variable (l : QuotientWithNullFibers bX bZ) (r : QuotientWithNullFibers bY bZ) (p : NestedCompression bZ (nonsingletonFibers l.q) U c) {n : ℕ}

omit [CompactSpace Y] [CompactSpace Z] in
theorem injOn_singletonFibers (r : QuotientWithNullFibers bY bZ) {E : Set Z}
    (k : Disjoint E (nonsingletonFibers r.q)) :
    InjOn r.q (r.q ⁻¹' E) := by
  intro x u y v q; by_contra h
  exact disjoint_left.mp k (show r.q x ∈ E from u) ⟨x, y, rfl, q.symm, h⟩

omit [CompactSpace X] [CompactSpace Z] in
/-- Extend the boundary parametrization over the initial x-ball without requiring closeness.
The map used here is NOT claimed to approximate l. -/
theorem exists_relative_homeomorph (v : BallPair n univ bX) (h : BallPair n univ bZ) :
    ∃ q : X ≃ₜ Z, (∀ x ∈ bX, q x = l.q x) ∧ (∀ x, q x ∈ bZ ↔ x ∈ bX) := by
  have m : l.q '' bX = bZ :=
    (congrArg (l.q '' ·) l.boundary_preimage.symm).trans (image_preimage_eq _ l.surj)
  let a := CompactGraph.ofInjection v.edge_compact l.q l.cont.continuousOn m
    ((injOn_singletonFibers l l.boundary_singleton).mono (subset_of_eq l.boundary_preimage.symm))
  obtain ⟨f, k⟩ := v.extend h a
  let g := ((Homeomorph.Set.univ X).symm.trans f.map).trans (Homeomorph.Set.univ Z)
  have e (x) : f.rel x (g x) := f.graph_map ⟨x, mem_univ _⟩
  refine ⟨g, fun x u => ?_, fun x => (k.matches (e x)).symm⟩
  exact f.unique_right (e x) (k.maps (show a.rel x (l.q x) from CompactGraph.ofInjection_iff.mpr ⟨u, rfl⟩))

omit [CompactSpace X] [CompactSpace Z] in
theorem exists_embedding (k : Disjoint p.outerClosed (nonsingletonFibers r.q))
    (b : BallPair n univ bX)
    (h : BallPair n univ bZ) :
    ∃ i : X → Y, IsEmbedding i ∧ range i = r.q ⁻¹' p.outerClosed ∧
      (∀ x : X, r.q (i x) ∈ p.outerOpen ↔ x ∉ bX) ∧
      ∀ x ∈ bX, p.τ (l.q x) = r.q (i x) := by
  let P := r.q ⁻¹' p.outerClosed
  let v := CompactGraph.ofInjection (show IsCompact P from (p.isClosed_outer.preimage r.cont).isCompact)
    r.q r.cont.continuousOn (image_preimage_eq p.outerClosed r.surj) (injOn_singletonFibers r k)
  obtain ⟨j, a, d⟩ := exists_relative_homeomorph l b h
  let e := p.embed.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr p.range_compression)
  let f := (j.trans e).trans v.symm.map
  let m := (Subtype.val : P → Y) ∘ f
  have W (x : X) : r.q (m x) = p.τ (j x) :=
    CompactGraph.ofInjection_iff.mp (show v.rel _ _ from (v.symm.graph_map (e (j x)))) |>.2
  refine ⟨m, IsEmbedding.subtypeVal.comp f.isEmbedding, ?_, ?_, ?_⟩
  · rw [Set.range_comp, f.surjective.range_eq, image_univ, Subtype.range_coe]
  · intro x; rw [W, p.mem_outer_iff, d x]
  · rintro x u; rw [W, a x u]

omit [CompactSpace X] [CompactSpace Y] [CompactSpace Z] in
theorem exists_modified_map {i : X → Y} (v : IsEmbedding i) (h : range i = r.q ⁻¹' p.outerClosed)
    (a : ∀ x, r.q (i x) ∈ p.outerOpen ↔ x ∉ bX)
    (d : ∀ x ∈ bX, p.τ (l.q x) = r.q (i x)) :
    ∃ f : Y → Z, Continuous f ∧ (∀ x : X, f (i x) = p.τ (l.q x)) ∧
      ∀ y, r.q y ∉ p.outerOpen → f y = r.q y := by
  classical
  let e := v.toHomeomorph
  let f (y : Y) := if t : y ∈ range i then p.τ (l.q (e.symm ⟨y, t⟩)) else r.q y
  have m (x : X) : f (i x) = p.τ (l.q x) := by
    unfold f; split
    · rw [show (⟨_, _⟩ : range i) = e x from rfl, e.symm_apply_apply]
    · exact False.elim ((by assumption : i x ∉ range i) (mem_range_self _))
  have s (y : Y) (t : r.q y ∉ p.outerOpen) : f y = r.q y := by
    by_cases q : y ∈ range i
    · obtain ⟨b, rfl⟩ := q
      rw [m, d b]; by_contra e; exact t ((a b).mpr e)
    exact dite_eq_right q
  refine ⟨f, ?_, m, s⟩
  apply continuousOn_univ.mp
  rw [show (univ : Set Y) = range i ∪ r.q ⁻¹' p.outerOpenᶜ from eq_comm.mp
    (eq_univ_of_forall (fun x => by
      by_cases c : r.q x ∈ p.outerOpen; exact Or.inl (subset_of_eq h.symm (p.outerOpen_subset c)); exact Or.inr c))]
  refine ContinuousOn.union_of_isClosed ?_ (r.cont.continuousOn.congr (fun x b => s x b))
    ?_ (p.isOpen_outer.isClosed_compl.preimage r.cont)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    refine (p.embed.continuous.comp (l.cont.comp e.symm.continuous)).congr (fun x => ?_)
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]; exact (m y).symm
  rw [h]; exact p.isClosed_outer.preimage r.cont

/-- Replication at one position. -/
structure LocalizedReplacement where
  i : X → Y
  embed : IsEmbedding i
  source : range i = r.q ⁻¹' p.outerClosed
  quotientMap : QuotientWithNullFibers bY bZ
  quotient_on_image (x : X) : quotientMap.q (i x) = p.τ (l.q x)
  quotient_on_compl (y : Y) : r.q y ∉ p.outerOpen → quotientMap.q y = r.q y
  preimage_outerClosed_iff (y : Y) : quotientMap.q y ∈ p.outerClosed ↔ r.q y ∈ p.outerClosed
  preimage_outerOpen_iff (y : Y) : quotientMap.q y ∈ p.outerOpen ↔ r.q y ∈ p.outerOpen
  singular_subset : nonsingletonFibers quotientMap.q ⊆ (nonsingletonFibers r.q) ∪ p.τ '' (nonsingletonFibers l.q)

-- For big or singular fiber, express as old (outside) or compressed pocket.
omit [CompactSpace Z] in
theorem exists_replacement (b : BallPair n univ bX) (c : BallPair n univ bZ)
    (u : Disjoint p.outerClosed (closure (nonsingletonFibers r.q)))
    (s : Disjoint p.outerClosed bZ) : Nonempty (LocalizedReplacement l r p) := by
  obtain ⟨i, h, d, a, f⟩ := p.exists_embedding l r (u.mono_right subset_closure) b c
  obtain ⟨R, C, Q, E⟩ := p.exists_modified_map l r h d a f
  have F (y : Y) : R y ∈ p.outerClosed ↔ r.q y ∈ p.outerClosed := by
    by_cases v : r.q y ∈ p.outerClosed
    · obtain ⟨x, k⟩ := subset_of_eq d.symm (show y ∈ r.q ⁻¹' p.outerClosed from v)
      rw [← k, Q]; exact iff_of_true (p.in_broad ..) (k.symm ▸ v)
    rw [E _ (notMem_subset p.outerOpen_subset v)]
  have H (y : Y) : R y ∈ p.outerOpen ↔ r.q y ∈ p.outerOpen := by
    by_cases v : r.q y ∈ p.outerClosed
    · obtain ⟨x, k⟩ := subset_of_eq d.symm (show y ∈ r.q ⁻¹' p.outerClosed from v)
      rw [← k, a, Q, p.mem_outer_iff, l.at_rim]
    rw [E _ (notMem_subset p.outerOpen_subset v)]
  have split {x y : Y} (t : R x = R y) :
      (R x = r.q x ∧ R y = r.q y) ∨ ∃ a b, x = i a ∧ y = i b ∧ l.q a = l.q b := by
    by_cases v : R x ∈ p.outerClosed
    · right; obtain ⟨a, rfl⟩ := subset_of_eq d.symm ((F _).mp v)
      obtain ⟨b, rfl⟩ := subset_of_eq d.symm ((F _).mp (t ▸ v))
      rw [Q, Q] at t; exact ⟨a, b, rfl, rfl, p.embed.injective t⟩
    exact Or.inl ⟨E x (notMem_subset p.outerOpen_subset (mt (F x).mpr v)),
      E y (notMem_subset p.outerOpen_subset (mt (F y).mpr (t ▸ v)))⟩
  have here : nonsingletonFibers R ⊆ nonsingletonFibers r.q ∪ p.τ '' (nonsingletonFibers l.q) := by
    rintro z ⟨x, y, rfl, t, k⟩; rcases split t.symm with ⟨e, j⟩|⟨a, b, rfl, rfl, v⟩
    · exact Or.inl ⟨x, y, e.symm, j.symm.trans t, k⟩
    rw [Q]; exact Or.inr ⟨l.q a, ⟨a, b, rfl, v.symm, mt (congrArg i) k⟩, rfl⟩
  have L (x : Y) : R x ∈ bZ ↔ r.q x ∈ bZ := by
    by_cases v : r.q x ∈ p.outerClosed
    · exact iff_of_false (disjoint_left.mp s ((F x).mpr v)) (disjoint_left.mp s v)
    rw [E _ (notMem_subset p.outerOpen_subset v)]
  refine ⟨i, h, d, {
    q := R
    cont := C
    boundary_singleton := ?_
    surj := ?_
    boundary_preimage := ?_
    null_fibers := ?_
    nowhereDense := IsNowhereDense.mono here (thin_union _ _ r.nowhereDense
      (p.embed.toIsEmbedding.toIsInducing.isNowhereDense_image l.nowhereDense)) }, Q, E, F, H, here⟩
  · intro z; by_cases h : z ∈ p.outerClosed
    · obtain ⟨y, e⟩ := subset_of_eq p.range_compression.symm h
      obtain ⟨v, rfl⟩ := l.surj y
      exact ⟨i v, (Q v).trans e⟩
    obtain ⟨y, rfl⟩ := r.surj z; exact ⟨y, E _ (notMem_subset p.outerOpen_subset h)⟩
  · ext x; exact (L x).trans (r.at_rim x)
  · apply disjoint_left.mpr; rintro z g h
    rcases here h with t|⟨t, v, e⟩
    · exact disjoint_left.mp r.boundary_singleton g t
    exact disjoint_left.mp s (e ▸ p.in_broad t) g
  intro ε w
  obtain ⟨η, k, v⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.continuous) ε w
  refine Finite.subset (Finite.union (r.null_fibers ε w) ((l.null_fibers _ k).image p.τ)) ?_
  rintro z ⟨x, y, rfl, t, k⟩
  rcases split t.symm with ⟨e, j⟩|⟨a, b, rfl, rfl, z⟩
  · exact Or.inl ⟨x, y, e.symm, j.symm.trans t, k⟩
  rw [Q]; exact Or.inr ⟨l.q a, ⟨a, b, rfl, z.symm, le_of_not_gt (fun t => k.not_gt (v t))⟩, rfl⟩
end NestedCompression

end
end GeometricTopology.Shrinking

end

end OAI
