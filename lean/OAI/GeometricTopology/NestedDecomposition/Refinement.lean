module

public import OAI.GeometricTopology.InvarianceOfDomain.NestedLimit
public import OAI.GeometricTopology.NestedDecomposition.Relative

namespace OAI

@[expose] public section

namespace GeometricTopology.NestedDecomposition
open Set Function Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain
set_option autoImplicit false
noncomputable section
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {D : ℕ → Type} [∀ n, Finite (D n)] {L : ∀ n, D (n+1) → D n}

/-- Abstract point set data for threads approaching an endpoint inside a collection of
auxiliary 4-balls. In the standard model side of the design these are allowed to be
solid tori times intervals, instead. -/
structure ShrinkingCover (s : ℕ → Set X) (c : ∀ n, D n → Set X) (L : ∀ n, D (n+1) → D n) : Prop where
  monotone : Monotone s
  closed (n i) : IsClosed (c n i)
  nested (n i) : c (n+1) i ⊆ c n (L n i)
  meets_stage (n i) : (s n ∩ c n i).Nonempty
  avoids_previous (n i) : Disjoint (s n) (c (n+1) i)
  disjoint (n) : Pairwise (Disjoint on c n)
  shrink (ε : ℝ) (m : 0<ε) : ∀ᶠ n in atTop, ∀ i, HasSmallImage ε id (c n i)

namespace ShrinkingCover
variable {c t : ∀ n, D n → Set X} {s : ℕ → Set X} (p : ShrinkingCover s c L)
include p
omit [CompactSpace X] [∀ (n : ℕ), Finite (D n)] in
lemma unions_antitone : Antitone (fun n => ⋃ i, c n i) := antitone_nat_of_succ_le
  (fun n => iUnion_subset (fun i => (p.nested n i).trans (subset_iUnion ..)))

omit [CompactSpace X] [∀ (n : ℕ), Finite (D n)] in
theorem disjoint_limit : Disjoint (⋃ n, s n) (NestedBalls.limit c) :=
    disjoint_iUnion_left.mpr (fun n => disjoint_left.mpr
  (fun x h k => by obtain ⟨i, t⟩ := mem_iUnion.mp (mem_iInter.mp k (n+1)); exact disjoint_left.mp (p.avoids_previous n i) h t))

omit [CompactSpace X] [∀ (n : ℕ), Finite (D n)] in
theorem limit_subset_closure : NestedBalls.limit c ⊆ closure (⋃ n, s n) := by
  intro x h; rw [Metric.mem_closure_iff]
  intro ε k; obtain ⟨n, u⟩ := (p.shrink ε k).exists
  obtain ⟨i, v⟩ := mem_iUnion.mp (mem_iInter.mp h n)
  obtain ⟨y, k, m⟩ := p.meets_stage n i; exact ⟨y, mem_iUnion.mpr ⟨n, k⟩, u i x v y m⟩

-- Extension pads *enclosing* the knots can cross the finite exploration in ways which would
-- make the ShrinkingCover data insufficient; check that their limit is unchanged.
omit [CompactSpace X] in
theorem limit_eq {B : ∀ n, D n → Set X} (u : ∀ n i, c n i ⊆ B n i) (h : NestedBalls B) :
    NestedBalls.limit c = NestedBalls.limit B := by
  apply subset_antisymm (iInter_mono (fun i => iUnion_mono (u i)))
  intro z t; apply mem_iInter.mpr; intro n
  rw [← (isClosed_iUnion_of_finite (p.closed n)).closure_eq]; apply Metric.mem_closure_iff.mpr
  intro ε k
  obtain ⟨l, g, v⟩ := ((h.shrinks ε k).and (eventually_ge_atTop n)).exists
  obtain ⟨i, a⟩ := mem_iUnion.mp (mem_iInter.mp t l)
  obtain ⟨x, d, f⟩ := p.meets_stage l i
  exact ⟨x, p.unions_antitone v (mem_iUnion.mpr ⟨i, f⟩), g i z a x (u _ _ f)⟩
end ShrinkingCover

/-- As two collars peel off in the design, there's no need for whole compatible
maps on the shrinking domains leading to the unexplored points. It's just successive
elongations of the *partial* data. -/
structure CompatibleRefinements (s : ℕ → Set X) (c : ∀ n, D n → Set X) (v : ℕ → Set Y)
    (d : ∀ n, D n → Set Y)
    (L : ∀ n, D (n+1) → D n) (p : ∀ n, CompactGraph (s n) (v n)) : Prop where
  model : ShrinkingCover s c L
  ambient : ShrinkingCover v d L
  extends_graph (i) : (p (i+1)).Enlarges (p i)
  graph_subset (n) : (p (n+1)).graph ⊆ (p n).graph ∪ ⋃ i, c n i ×ˢ d n i

namespace CompatibleRefinements
variable {c : ∀ n, D n → Set X} {d : ∀ n, D n → Set Y} {s : ℕ → Set X} {v : ℕ → Set Y} {p : ∀ n, CompactGraph (s n) (v n)}
    (t : CompatibleRefinements s c v d L p)
include t

omit [CompactSpace X] [CompactSpace Y] in
lemma graph_container (n) : closure (⋃ i, (p i).graph) ⊆ (p n).graph ∪ ⋃ i, c n i ×ˢ d n i := by
  have M : Monotone (fun n => (p n).graph) := monotone_nat_of_le_succ t.extends_graph
  let V (n) := (p n).graph ∪ ⋃ i, c n i ×ˢ d n i
  have h : Antitone V := antitone_nat_of_succ_le (fun n => union_subset (t.graph_subset n)
    (Subset.trans (iUnion_subset (fun i => (prod_mono (t.model.nested n i) (t.ambient.nested n i)).trans (subset_iUnion (fun i => c n i ×ˢ d n i) (L n i)))) subset_union_right))
  refine closure_minimal (iUnion_subset (fun i =>?_)) ((p n).compact.isClosed.union
    (isClosed_iUnion_of_finite fun i => (t.model.closed n i).prod (t.ambient.closed n i)))
  rcases le_total i n with a|a; exact (M a).trans subset_union_left; exact subset_union_left.trans (h a)

omit [CompactSpace X] [CompactSpace Y] in
lemma mem_limits {x : X×Y} (h : x ∈ closure (⋃ i, (p i).graph)) (e : ∀ i, x ∉ (p i).graph) :
    x.1 ∈ NestedBalls.limit c ∧ x.2 ∈ NestedBalls.limit d := by
  have i (n) := mem_iUnion.mp ((t.graph_container n h).resolve_left (e n))
  exact ⟨mem_iInter.mpr (fun n => mem_iUnion.mpr ((i n).imp (fun _ h => h.1))), mem_iInter.mpr
    (fun n => mem_iUnion.mpr ((i n).imp (fun _ h => h.2)))⟩

omit [∀ (n : ℕ), Finite (D n)] t in
theorem exists_right (x : X) : x ∈ closure (⋃ i, s i) ↔ ∃ y : Y, (x, y) ∈ closure
    (⋃ i, (p i).graph) := by
  have c : closure (⋃ i, s i) = Prod.fst '' closure (⋃ i, (p i).graph) := by
    have h : Prod.fst '' (⋃ i, (p i).graph) = ⋃ i, s i := by
      rw [image_iUnion]; congr; ext i x
      simp [mem_image, CompactGraph.graph, (p i).source_iff]
    rw [← h]; exact Subset.antisymm (continuous_fst.isClosedMap.closure_image_subset _) (image_closure_subset_closure_image continuous_fst)
  rw [c]; simp [mem_image] -- may not see x=

omit [CompactSpace X] [CompactSpace Y] [∀ (n : ℕ), Finite (D n)] in
lemma reverse : CompatibleRefinements v d s c L (fun i => (p i).symm) :=
 { model := t.ambient
   ambient := t.model
   extends_graph := fun i x h => t.extends_graph i (show x.swap ∈ (p i).graph from h)
   graph_subset := fun i x h => (t.graph_subset i (show x.swap ∈ (p (i+1)).graph from h)).imp id (fun u => by
     obtain ⟨i, d⟩ := mem_iUnion.mp u; exact mem_iUnion.mpr ⟨i, d.2, d.1⟩) }

omit t [CompactSpace X] [CompactSpace Y] in
lemma mem_swapped_graph {x : X×Y} : x.swap ∈ closure (⋃ i, (p i).symm.graph) ↔ x ∈ closure
    (⋃ i, (p i).graph) := by
  change (x ∈ (Homeomorph.prodComm X Y) ⁻¹' closure (⋃ i, (p i).symm.graph)) ↔ _
  rw [Homeomorph.preimage_closure, preimage_iUnion]; rfl

omit [CompactSpace X] [CompactSpace Y] in
theorem unique_right {x : X} {y y' : Y} (h : (x, y) ∈ closure (⋃ i, (p i).graph))
    (f : (x, y') ∈ closure (⋃ i, (p i).graph)) : y = y' := by
  by_cases a : x ∈⋃ i, s i
  · have H (y : Y) (h : (x, y) ∈ closure (⋃ i, (p i).graph)) : ∃ i, (p i).rel x y := by
      by_contra! i; exact disjoint_left.mp t.model.disjoint_limit a (t.mem_limits h i).1
    obtain ⟨i, v⟩ := H y h; obtain ⟨j, w⟩ := H y' f
    exact (p (max i j)).unique_right (x := x) (y := y) (y' := y')
      (monotone_nat_of_le_succ (f := fun n => (p n).graph) t.extends_graph (le_max_left i j) (show (x, y) ∈ _ from v))
      (monotone_nat_of_le_succ (f := fun n => (p n).graph) t.extends_graph (le_max_right i j) (show (x, y') ∈ _ from w))
  by_contra v
  obtain ⟨n, i⟩ := (t.ambient.shrink _ (dist_pos.mpr v)).exists
  obtain ⟨u, z⟩ := mem_iUnion.mp ((t.graph_container n h).resolve_left
    (fun k => a (mem_iUnion.mpr ⟨n, (p n).mem_source (show (p n).rel x y from k)⟩)))
  obtain ⟨w, k⟩ := mem_iUnion.mp ((t.graph_container n f).resolve_left
    (fun k => a (mem_iUnion.mpr ⟨n, (p n).mem_source (show (p n).rel x y' from k)⟩)))
  obtain rfl : u = w := Classical.byContradiction (fun e => disjoint_left.mp (t.model.disjoint n e) z.1 k.1)
  exact lt_irrefl _ (show dist y y' < _ from i u _ z.2 _ k.2)

def limitGraph : CompactGraph (closure (⋃ i, s i)) (closure (⋃ i, v i)) where
  rel x y := (x, y) ∈ closure (⋃ i, (p i).graph)
  compact := isClosed_closure.isCompact
  source_iff := (exists_right (p := p) _).symm
  target_iff := by intro x; rw [exists_right (p := fun i => (p i).symm)]; exact exists_congr fun a => (mem_swapped_graph (x := (a, x))).symm
  injective_iff := fun h k => ⟨by rintro rfl; exact t.unique_right h k, by rintro rfl; exact t.reverse.unique_right (mem_swapped_graph.mpr h) (mem_swapped_graph.mpr k)⟩

lemma extends_each (n : ℕ) : t.limitGraph.Enlarges (p n) := fun _a i => subset_closure (s :=⋃ n, (p n).graph) ((subset_iUnion (fun n => (p n).graph) n) i)

lemma matches_limits : t.limitGraph.Matches (NestedBalls.limit c) (NestedBalls.limit d) := by
  intro x y h; by_cases d0 : ∃ n, (p n).rel x y
  · obtain ⟨n, i⟩ := d0; exact iff_of_false
      (disjoint_left.mp t.model.disjoint_limit (mem_iUnion.mpr ⟨n, (p n).mem_source i⟩))
      (disjoint_left.mp t.ambient.disjoint_limit (mem_iUnion.mpr ⟨n, (p n).mem_target i⟩))
  obtain ⟨u, v⟩ := t.mem_limits (x := (x, y)) h (fun i p => d0 ⟨i, p⟩); exact iff_of_true u v

lemma closure_union_eq : closure (⋃ i, s i) = (⋃ i, s i) ∪ NestedBalls.limit c := by
  refine Subset.antisymm ?_ (union_subset subset_closure t.model.limit_subset_closure)
  intro x h; by_cases k : x ∈⋃ i, s i; exact Or.inl k
  obtain ⟨y, q⟩ := (exists_right (p := p) _).1 h
  exact Or.inr (t.mem_limits q (fun n p' => k (mem_iUnion.mpr ⟨n,
    (p n).mem_source (show (p n).rel x y from p')⟩))).1

end CompatibleRefinements
end
end GeometricTopology.NestedDecomposition

end

end OAI
