module

public import OAI.GeometricTopology.Shrinking.Support
public import OAI.GeometricTopology.Shrinking.UniformLimit
public import OAI.GeometricTopology.BallPair.Faces

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section

namespace QuotientComparison

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {bX : Set X} {bY : Set Y} {bZ U : Set Z}
    {z : Z} (p : QuotientComparison bX bY bZ) {n : ℕ} {N : Set (X×Y)}

omit [CompactSpace Z] in
/-- Freeze over another region. Exact formal step; not claiming continuity of the relation
as a single-valued function in either direction yet! `keep` and the **pointwise graph** on all its
preimages grow. -/
theorem insert_replacement (d : NestedCompression bZ (nonsingletonFibers p.left.q) U z)
    (v : BallPair n univ bX) (w : BallPair n univ bZ)
    (u : Disjoint d.outerClosed (closure (nonsingletonFibers p.right.q))) (h : Disjoint d.outerClosed p.fixedSet)
    (e : p.graph ⊆ N) (t : (p.left.q ⁻¹' d.outerClosed) ×ˢ (p.right.q ⁻¹' d.outerClosed) ⊆ N) :
    ∃ b : QuotientComparison bX bY bZ, b.fixedSet = p.fixedSet ∪ d.innerClosed ∧ b.left = p.left ∧
      b.fixedGraph.Enlarges p.fixedGraph ∧ b.graph ⊆ N := by
  obtain ⟨j⟩ := d.exists_replacement p.left p.right v w u (h.mono_right p.inside)
  have g : Disjoint d.innerClosed p.fixedSet := h.mono_left (subset_trans d.innerClosed_subset d.outerOpen_subset)
  have free : Disjoint d.outerClosed (nonsingletonFibers p.right.q) := u.mono_right subset_closure
  let L := p.fixedSet ∪ d.innerClosed
  have x (y : Y) (u : p.right.q y ∈ p.fixedSet) : j.quotientMap.q y = p.right.q y :=
    j.quotient_on_compl y (fun i => disjoint_left.mp h (d.outerOpen_subset i) u)
  have H : p.right.q ⁻¹' p.fixedSet = j.quotientMap.q ⁻¹' p.fixedSet := by
    ext y; change p.right.q y ∈ p.fixedSet ↔ j.quotientMap.q y ∈ p.fixedSet; constructor <;> intro b
    · exact (x y b).symm ▸ (show p.right.q y ∈ p.fixedSet from b) -- motive
    exact j.quotient_on_compl y (fun i => disjoint_left.mp h (d.outerOpen_subset ((j.preimage_outerOpen_iff y).mpr i)) b) ▸ b
  have narrow (x : Z) : d.τ x ∈ d.innerClosed ↔ x ∈ d.innerClosed := by
    constructor
    · intro b; rw [← d.embed.injective (d.fixes_inner _ b)]; exact b
    · intro b; rwa [d.fixes_inner x b]
  have F : j.i '' (p.left.q ⁻¹' d.innerClosed) = j.quotientMap.q ⁻¹' d.innerClosed := by
    ext y; constructor
    · rintro ⟨u, h, rfl⟩
      rw [mem_preimage, j.quotient_on_image, narrow]; exact h
    intro b; obtain ⟨x, rfl⟩ := subset_of_eq j.source.symm ((j.preimage_outerClosed_iff _).mp (d.outerOpen_subset (d.innerClosed_subset b)))
    rw [mem_preimage, j.quotient_on_image, narrow] at b; exact mem_image_of_mem _ b
  let Z0 := CompactGraph.ofInjection ((d.isClosed_inner.preimage p.left.cont).isCompact) j.i
    j.embed.continuous.continuousOn F j.embed.injective.injOn
  have f : p.fixedGraph.Agrees Z0 := by
    intro x y a b q v
    have B := Z0.mem_source v; have o := Z0.mem_target v
    apply iff_of_false
    · rintro rfl; exact disjoint_left.mp g B (p.fixedGraph.mem_source q)
    rintro rfl; exact disjoint_left.mp g o (subset_of_eq H (p.fixedGraph.mem_target q))
  let Q := (p.fixedGraph.glueUnion Z0 f).cast (preimage_union ..).symm (show _ = j.quotientMap.q ⁻¹' L from
    (congrArg (· ∪ (j.quotientMap.q ⁻¹' d.innerClosed)) H).trans (preimage_union ..).symm)
  let k : QuotientComparison bX bY bZ := {
    left := p.left
    right := j.quotientMap
    fixedSet := L
    inside := p.inside.trans subset_union_left
    fixed_closed := p.fixed_closed.union d.isClosed_inner
    fixedGraph := Q
    commutes := ?o
    regular_frontier_left := ?l
    regular_frontier_right := ?r
    separateLeft := ?i
    separateRight := ?j }
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  case l =>
    apply disjoint_left.mpr; intro z m i
    rcases frontier_union_subset _ _ m with ⟨t,-⟩|⟨-, t⟩
    · exact disjoint_left.mp p.regular_frontier_left t i
    exact disjoint_left.mp d.disjoint_innerShell ⟨d.isClosed_inner.frontier_subset t,
      notMem_subset (d.isOpen_inner.subset_interior_iff.mpr d.innerOpen_subset) t.2⟩ i
  case r =>
    apply disjoint_left.mpr; intro z m i
    rcases frontier_union_subset _ _ m with ⟨t,-⟩|⟨-, t⟩
    · rcases j.singular_subset i with t'|⟨x, e, q⟩
      · exact disjoint_left.mp p.regular_frontier_right t t'
      exact disjoint_left.mp h (q ▸ d.in_broad x) (p.fixed_closed.frontier_subset t)
    have l := d.isClosed_inner.frontier_subset t
    rcases j.singular_subset i with t'|⟨x, e, q⟩
    · exact disjoint_left.mp free (d.outerOpen_subset (d.innerClosed_subset l)) t'
    have b : x = z := d.embed.injective (q.trans (d.fixes_inner z l).symm)
    exact disjoint_left.mp d.disjoint_innerShell ⟨l, notMem_subset (d.isOpen_inner.subset_interior_iff.mpr d.innerOpen_subset) t.2⟩
      (b ▸ e)
  case i =>
    intro z m i o; have l := closure_mono j.singular_subset o; rw [closure_union] at l
    rcases l with l|l; exact p.separateLeft z (fun h => m (Or.inl h)) i l
    have g : z ∈ d.outerClosed := closure_minimal (fun _ h => subset_of_eq d.range_compression (image_subset_range _ _ h))
      d.isClosed_outer l
    by_cases h : z ∈ d.outerOpen
    · exact d.avoids_image_closure z ⟨h, fun t => m (Or.inr t)⟩ i l
    exact disjoint_left.mp d.disjoint_outerShell ⟨g, h⟩ i
  case j =>
    intro z m i
    rcases j.singular_subset i with t|⟨x, t, e⟩
    · exact p.separateRight z (fun h => m (Or.inl h)) t
    refine d.avoids_closure z ⟨?_, fun t => m (Or.inr t)⟩ ⟨x, t, e⟩
    exact e ▸ ((d.mem_outer_iff x).mpr (fun h => disjoint_left.mp p.left.boundary_singleton h t))
  case o =>
    rintro a b (f|k)
    · exact (p.commutes _ _ f).trans (x _ (p.fixedGraph.mem_target f)).symm
    obtain ⟨t, rfl⟩ := CompactGraph.ofInjection_iff.mp k
    rw [j.quotient_on_image, d.fixes_inner _ t]
  · rfl
  · rfl
  · exact p.fixedGraph.enlarges_left Z0 f
  rintro ⟨a, b⟩ H
  change (a, b) ∈ N
  rcases H with (w|w)|w
  · exact e (Or.inl w)
  · change Z0.rel a b at w
    obtain ⟨u, rfl⟩ := CompactGraph.ofInjection_iff.mp w
    exact t ⟨d.outerOpen_subset (d.innerClosed_subset u), subset_of_eq j.source (mem_range_self _)⟩
  change p.left.q a ∉ L ∧ p.left.q a = j.quotientMap.q b at w
  by_cases b' : p.right.q b ∈ d.outerClosed
  · exact t ⟨show p.left.q a ∈ d.outerClosed from w.2.symm ▸ ((j.preimage_outerClosed_iff b).mpr b'), b'⟩
  exact e (Or.inr ⟨fun t => w.1 (Or.inl t), w.2.trans (j.quotient_on_compl _ (notMem_subset d.outerOpen_subset b'))⟩)

end QuotientComparison

end
end GeometricTopology.Shrinking

end
end OAI

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 [CompactSpace X] [CompactSpace Y] [CompactSpace Z] {A bX : Set X} {bY : Set Y}
 {bZ : Set Z} {n : ℕ}

namespace NestedCompression

def transport {u : X} {K : Set X} {S D : Set Y} (p : NestedCompression bX A K u) (f : X ≃ₜ Y)
    (h : bX = f ⁻¹' bY) (e : f '' A = S) (k : f '' K ⊆ D) : NestedCompression bY S D (f u) := by
  let g := ⇑f ∘ p.τ ∘ ⇑f.symm
  have H (x : X) : g (f x) = f (p.τ x) := by simp [g]
  have v : g '' S = f '' (p.τ '' A) := by
    rw [← e, image_image]; simp_rw [H]; rw [image_image]
  refine {
    outerClosed := f '' p.outerClosed
    outerOpen := f '' p.outerOpen
    innerClosed := f '' p.innerClosed
    innerOpen := f '' p.innerOpen
    isClosed_outer := f.isClosedMap _ p.isClosed_outer
    isOpen_outer := f.isOpenMap _ p.isOpen_outer
    isClosed_inner := f.isClosedMap _ p.isClosed_inner
    isOpen_inner := f.isOpenMap _ p.isOpen_inner
    subset_destination := (image_mono p.subset_destination).trans k
    innerOpen_subset := image_mono p.innerOpen_subset
    innerClosed_subset := image_mono p.innerClosed_subset
    outerOpen_subset := image_mono p.outerOpen_subset
    mem_inner := mem_image_of_mem _ p.mem_inner
    disjoint_outerShell := ?_
    disjoint_innerShell := ?_
    τ := g
    embed := f.isClosedEmbedding.comp (p.embed.comp f.symm.isClosedEmbedding)
    range_compression := ?_
    preimage_outerOpen := ?_
    fixes_inner := ?_
    avoids_closure := ?_
    avoids_image_closure := ?_ }
  · exact e ▸ image_sdiff f.injective _ _ ▸ disjoint_image_of_injective f.injective p.disjoint_outerShell
  · exact e ▸ image_sdiff f.injective _ _ ▸ disjoint_image_of_injective f.injective p.disjoint_innerShell
  · rw [range_comp, range_comp, f.symm.surjective.range_eq, image_univ, p.range_compression]
  · ext x; obtain ⟨x, rfl⟩ := f.surjective x
    rw [mem_preimage, H, f.injective.mem_set_image, p.mem_outer_iff, h]; rfl
  · rintro _ ⟨x, h, rfl⟩; rw [H, p.fixes_inner x h]
  · intro y; obtain ⟨x, rfl⟩ := f.surjective y
    rw [v, ← e, ← Homeomorph.image_closure, ← image_sdiff f.injective]
    simpa using p.avoids_closure x
  intro y; obtain ⟨x, rfl⟩ := f.surjective y
  rw [v, ← e, ← Homeomorph.image_closure, ← image_sdiff f.injective]; simpa using p.avoids_image_closure x

omit [CompactSpace Z] in
theorem exists_compression (h : BallPair n univ bZ) {c : Z} {A U : Set Z}
    (o : U ∈ 𝓝 c) (f : U ⊆ bZᶜ) (k : A.Countable) (d : IsNowhereDense A) :
    Nonempty (NestedCompression bZ A U c) := by
  let B := Ball (CoordinateSpace n)
  obtain ⟨p, s⟩ := BallPair.exists_boundary_correspondence (BallPair.full (E := CoordinateSpace n) (n := n) (by simp [CoordinateSpace])) h
  let e : B ≃ₜ Z := ((Homeomorph.Set.univ _).symm.trans p.map).trans (Homeomorph.Set.univ _)
  have v : rim = e ⁻¹' bZ := by
    ext x; exact s (show p.rel x (e x) from p.graph_map ⟨x, mem_univ _⟩)
  have W : e ⁻¹' U ⊆ rimᶜ := fun x g d => f g (subset_of_eq v d) -- direction
  obtain ⟨x, rfl⟩ := e.surjective c
  obtain ⟨t⟩ := exists_nestedCompression (A := e ⁻¹' A) (U := e ⁻¹' U) (e.continuous.continuousAt.preimage_mem_nhds o)
    W (k.preimage e.injective) (by rw [← Homeomorph.image_symm];
                                   exact e.symm.isEmbedding.toIsInducing.isNowhereDense_image d)
  exact ⟨t.transport e v (image_preimage_eq _ e.surjective) (image_preimage_subset _ _)⟩
end NestedCompression

namespace QuotientComparison
variable (p : QuotientComparison bX bY bZ) (v : BallPair n univ bX) (w : BallPair n univ bZ)

omit [CompactSpace Z] in
lemma exists_product_neighborhood {x : Z} (t : x ∉ p.fixedSet) {N : Set (X × Y)} (o : IsOpen N)
    (h : p.graph ⊆ N) :
    ∃ U ∈ 𝓝 x, (p.left.q ⁻¹' U) ×ˢ (p.right.q ⁻¹' U) ⊆ N := by
  let f := Prod.map p.left.q p.right.q
  have c : IsClosed (f '' Nᶜ) := (o.isClosed_compl.isCompact.image
    (p.left.cont.prodMap p.right.cont)).isClosed
  have e : (x, x) ∈ (f '' Nᶜ)ᶜ := by
    rintro ⟨⟨a, b⟩, v, r⟩
    have d : p.left.q a = x := congrArg Prod.fst r
    exact v (h (Or.inr ⟨d ▸ t, d.trans (congrArg Prod.snd r.symm)⟩))
  obtain ⟨V, a, W, b, m⟩ := mem_nhds_prod_iff.mp (c.isOpen_compl.mem_nhds e)
  refine ⟨V ∩ W, inter_mem a b, fun z u => ?_⟩
  by_contra d; exact m (show f z ∈ V ×ˢ W from ⟨u.1.1, u.2.2⟩) (mem_image_of_mem f d)

include v w in
omit [CompactSpace Z] in
theorem enlarge_fixedSet (N : Set (X × Y)) (o : IsOpen N) (u : p.graph ⊆ N) {x : Z}
    (z : x ∈ nonsingletonFibers p.left.q) : ∃ a : QuotientComparison bX bY bZ, p.fixedSet ⊆ a.fixedSet ∧ a.fixedGraph.Enlarges p.fixedGraph ∧
      a.left = p.left ∧ x ∈ a.fixedSet ∧ a.graph ⊆ N := by
  by_cases h : x ∈ p.fixedSet; exact ⟨p, Subset.rfl, Subset.rfl, rfl, h, u⟩
  obtain ⟨B, i, r⟩ := p.exists_product_neighborhood h o u
  let U := (B ∩ p.fixedSetᶜ) ∩ (closure (nonsingletonFibers p.right.q))ᶜ
  obtain ⟨c⟩ := NestedCompression.exists_compression w (A := nonsingletonFibers p.left.q) (show U ∈ 𝓝 x from inter_mem
    (inter_mem i (p.fixed_closed.isOpen_compl.mem_nhds h))
    (isClosed_closure.isOpen_compl.mem_nhds (p.separateLeft x h z)))
    (fun _ t => notMem_subset p.inside t.1.2) p.left.null_fibers.countable p.left.nowhereDense
  obtain ⟨b, E, f, s, k⟩ := p.insert_replacement (N := N) c v w (disjoint_left.mpr (fun x u => (c.subset_destination u).2))
    (disjoint_left.mpr (fun x u => (c.subset_destination u).1.2)) u (fun z h => r ⟨(c.subset_destination h.1).1.1, (c.subset_destination h.2).1.1⟩)
  exact ⟨b, E.symm ▸ subset_union_left, s, f, E.symm ▸ Or.inr (c.innerOpen_subset c.mem_inner), k⟩

include v w in
omit [CompactSpace Z] in
theorem include_in_fixedSet {N : Set (X × Y)} (o : IsOpen N) (u : p.graph ⊆ N) (S : Finset Z) :
    (↑S : Set Z) ⊆ nonsingletonFibers p.left.q → ∃ a : QuotientComparison bX bY bZ, a.fixedGraph.Enlarges p.fixedGraph ∧ a.left = p.left ∧
        (↑S : Set Z) ⊆ a.fixedSet ∧ a.graph ⊆ N := by
  classical
  induction S using Finset.induction with
  | empty => intro; exact ⟨p, Subset.rfl, rfl, by simp, u⟩
  | insert c s h e =>
    intro b
    obtain ⟨k, K, d, m, i⟩ := e (fun _ h => b (Finset.mem_insert_of_mem h))
    obtain ⟨a, j, l, g, z, t⟩ := k.enlarge_fixedSet v w N o i (show c ∈ _ from d.symm ▸ b (Finset.mem_insert_self ..))
    refine ⟨a, l.trans K, g.trans d, fun x t => ?_, t⟩
    rcases Finset.mem_insert.mp t with rfl|u; exact z
    exact j (m u)

include v w in
omit [CompactSpace Z] in
theorem refine_smallFibers (N : Set (X × Y)) (o : IsOpen N) (u : p.graph ⊆ N) {ε : ℝ} (g : 0 < ε) :
    ∃ a : QuotientComparison bX bY bZ, a.fixedGraph.Enlarges p.fixedGraph ∧ a.graph ⊆ N ∧ HasSmallFibers a.graph ε := by
  let k := p.left.null_fibers ε g
  obtain ⟨q, j, E, h, t⟩ := p.include_in_fixedSet v w o u k.toFinset (fun x t => big_sub g (k.mem_toFinset.mp t))
  refine ⟨q, j, t, fun x y z => q.fiber_diameter_bound ?_ g x y z⟩
  rw [E]; exact fun x t => h (k.mem_toFinset.mpr t)

omit [CompactSpace Z] in
/-- Relative ball-to-ball shrinking, in the good-diagram version (feed in a single map by
putting the identity id:Y→Y on the right). Returns a compact graph approximating within an
arbitrary **open** relation, satisfying the exact frozen correspondence over the protected closed
region. -/
theorem approximate_graph (b : BallPair n univ bY) {V : Set (X × Y)} (o : IsOpen V) (u : p.graph ⊆ V)
    -- v & w included via explicit theorem binder? include above
    (v : BallPair n univ bX) (w : BallPair n univ bZ) :
    ∃ t : CompactGraph (univ : Set X) (univ : Set Y), t.Enlarges p.fixedGraph ∧ t.graph ⊆ V := by
  let T := { z : QuotientComparison bX bY bZ // z.fixedGraph.Enlarges p.fixedGraph }
  apply relation_limit (K := p.fixedGraph.graph) (R := fun z : T => z.val.graph) (s := ⟨p, Subset.rfl⟩)
    (fun i => i.val.graph_closed) (fun i x => i.val.surjective_left x) (fun i y => i.val.surjective_right y)
    (fun i x h => Or.inl (i.prop h)) o u
  · rintro ε h ⟨q, f⟩ N g k
    obtain ⟨r, s, t, u⟩ := q.refine_smallFibers v w N g k h; exact ⟨⟨r, s.trans f⟩, t, u⟩
  rintro ε h ⟨q, f⟩ N g k
  obtain ⟨r, s, t, u⟩ := q.reverse.refine_smallFibers b w (Prod.swap ⁻¹' N) (g.preimage continuous_swap)
    (fun ⟨y, x⟩ a => k (q.rev.mp a)) h
  let Q : T := ⟨r.reverse, (show r.reverse.fixedGraph.Enlarges q.fixedGraph from fun ⟨x, y⟩ e =>
    s (show (y, x) ∈ q.reverse.fixedGraph.graph from e)) |>.trans f⟩
  exact ⟨Q, fun ⟨x, y⟩ d => t (show (y, x) ∈ r.graph from r.rev.mp d), fun x y z t v => u (r.rev.mp t) (r.rev.mp v)⟩
end QuotientComparison

end
end GeometricTopology.Shrinking

end

end OAI
