module

public import OAI.AlgebraicTopology.LocalHomology.LocalBoundaries

namespace OAI

@[expose] public section
/-!
# Local homology of compact sets in and above the top degree

At a single chart, first for the finite union of convex compact images. Only
use relative point/fiber comparison, not blanket triangulations. Shrink
compact sets within an open where relation makes sense before gluing.
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter TopologicalSpace Metric SingularChains Chains Rel
open RelativeChains
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] [T2Space X] {n j : ℕ} {U V : Set X}

-- persist error outside single compacts.
lemma complementChains_nhds (x : Chains R X n) (h : x ∈ complementChains R U n) : ∃ V :
    Set X, IsOpen V ∧ U ⊆ V ∧ x ∈ complementChains R V n :=
   ⟨(supportSet x)ᶜ, (isCompact_supportSet x).isClosed.isOpen_compl, fun _ u v => (mem_supportedIn_iff x).1 h v u, (mem_supportedIn_iff x).2 (by rw [compl_compl])⟩
lemma primitive_nhds {x z} (h : IsPrimitive U (z : Chains R X n) x) : ∃ V :
    Set X, IsOpen V ∧ U ⊆ V ∧ IsPrimitive V z x := complementChains_nhds _ h
lemma cycles_nhds {x} (h : x ∈ cycles R U (n+1)) : ∃ V :
    Set X, IsOpen V ∧ U ⊆ V ∧ x ∈ cycles R V (n+1) := by
 simp_rw [cycle_iff_relative_boundary_zero] at *; exact primitive_nhds h
lemma boundaries_nhds {x} (h : x ∈ boundaries R U n) : ∃ V :
    Set X, IsOpen V ∧ U ⊆ V ∧ x ∈ boundaries R V n := by
 obtain ⟨y, t⟩ := (mem_boundaries_iff _).1 h; obtain ⟨V, v, k, l⟩ := complementChains_nhds _ t; exact ⟨V, v, k, (mem_boundaries_iff _).2 ⟨y, l⟩⟩

-- single-coordinate compacts
structure ConvexPatch (f : EuclideanChart X (n+1)) (K : Set X) : Prop where
  exists_compact_convex : ∃ A : Set (coordinateSpace (n+1)), IsCompact A ∧ Convex ℝ A ∧ f.val '' A = K

variable {f : EuclideanChart X (n+1)} {K L : Set X}
namespace ConvexPatch
omit [T2Space X] in
lemma isCompact (h : ConvexPatch f K) :
    IsCompact K := by obtain ⟨A, a, _, rfl⟩ := h.exists_compact_convex; exact a.image (map_continuous _)
omit [T2Space X] in
lemma subset_chart (h : ConvexPatch f K) :
    K ⊆ range f.val := by obtain ⟨A, _, _, rfl⟩ := h.exists_compact_convex; exact image_subset_range ..
omit [T2Space X] in
lemma inter (h : ConvexPatch f K) (b : ConvexPatch f L) : ConvexPatch f (K ∩ L) := by
 obtain ⟨A,a,e,rfl⟩:=h.exists_compact_convex; obtain ⟨B,z,k,rfl⟩:=b.exists_compact_convex; exact ⟨A∩B,a.inter z,e.inter k,image_inter f.prop.injective⟩ -- ext
omit [T2Space X] in
lemma exists_near (x : X) (k : x ∈ range f.val) (h : U ∈ 𝓝 x) : ∃ Q :
    Set X, ConvexPatch f Q ∧ Q ∈ 𝓝 x ∧ Q ⊆ U := by
 obtain ⟨x, rfl⟩ := k; obtain ⟨ε, a, v⟩ := nhds_basis_closedBall.mem_iff.1 (f.val.continuous.continuousAt.preimage_mem_nhds h); exact ⟨f.val '' (closedBall x ε), ⟨closedBall x ε, isCompact_closedBall .., convex_closedBall .., rfl⟩, f.prop.isOpenMap.image_mem_nhds (closedBall_mem_nhds _ a), image_subset_iff.mpr v⟩
end ConvexPatch

namespace HomologyAt
variable (R)
/-- each class can be stalk tested in top & higher degrees independently for each compact. -/
def DetectsBoundaries (n) (K : Set X) :=
    ∀ j : ℕ, n ≤ j → ∀ x ∈ cycles R K (j+1), (∀ p ∈ K, x ∈ boundaries R {p} (j+1)) → x ∈ boundaries R K (j+1)
lemma cycles_le_boundaries (v : HasEuclideanAtlas X (n+1)) (k : DetectsBoundaries R n K)
    (t : n< j) : cycles R K (j+1) ≤ boundaries R K (j+1) := by
 intro x h; exact k j t.le x h fun p w => (void_iff ..).1 (vanishes_elsewhere R v p (j+1) (by omega)) (cycles_antitone (singleton_subset_iff.mpr w) h)
theorem add (v : HasEuclideanAtlas X (n+1)) (c : IsClosed K) (l : IsClosed L)
    (p : DetectsBoundaries R n K) (q : DetectsBoundaries R n L)
    (r : DetectsBoundaries R n (K ∩ L)) : DetectsBoundaries R n (K ∪ L) := by
 intro j w x h t; apply RelativeChains.inter_le_boundaries_union K L c l (cycles_le_boundaries R v r (by omega)); exact ⟨p j w x (cycles_antitone subset_union_left h) (fun a b => t a (Or.inl b)), q j w x (cycles_antitone subset_union_right h) (fun a b => t a (Or.inr b))⟩
omit [T2Space X] in
lemma boundary_empty (x : Chains R X n) : x ∈ boundaries R ∅ n :=
    relative_boundary_of_disjoint_support _ (by rw [complementChains, compl_empty]; exact mem_supportedIn_univ x)
lemma detects_empty (X : Type*) [TopologicalSpace X] (n) : DetectsBoundaries R n (∅ : Set X) := fun _ _ x _ _ => boundary_empty R x
lemma detects_convexPatch (p : ConvexPatch f K) : DetectsBoundaries R n K := by
 rcases K.eq_empty_or_nonempty with t|⟨x, k⟩; rw [t]; exact detects_empty R X n
 intro j _ y z q; obtain ⟨A, a, h, rfl⟩ := p.exists_compact_convex; rcases k with ⟨x, k, rfl⟩; have l : f.val x ∈ f.val '' A := mem_image_of_mem _ k
 exact localize_at_point (f.val x) _ l (quasiIso_restrict_point R f a h k (compl_subset_compl.mpr (singleton_subset_iff.mpr l))) y z (q _ l)
lemma detects_union_patches {ι : Type*} (v : HasEuclideanAtlas X (n+1)) (s : Finset ι)
    (F : ι → Set X) (t : ∀ i, ConvexPatch f (F i)) : DetectsBoundaries R n (⋃ i ∈ s, F i) := by
 classical
 induction s using Finset.induction generalizing F with
 | empty => simpa using detects_empty R X n
 | insert i s h ih =>
   rw [Finset.set_biUnion_insert]; apply add R v (t i).isCompact.isClosed (s.isCompact_biUnion (fun i _ => (t i).isCompact)).isClosed (detects_convexPatch R (t i)) (ih F t); simpa [inter_iUnion] using ih (fun j => F i ∩ F j) (fun j => (t i).inter (t j))
lemma detects_compact_patch (k : HasEuclideanAtlas X (n+1)) (f : EuclideanChart X (n+1))
    (c : IsCompact K) (l : K ⊆ range f.val) : DetectsBoundaries R n K := by
 intro j h x t v; obtain ⟨Q, q0, Qb, Qz⟩ := cycles_nhds t
 have w (p : K) : ∃ U : Set X, ConvexPatch f U ∧ U ∈ 𝓝 p.val ∧ U ⊆ Q ∧ x ∈ boundaries R U (j+1) := by
   obtain ⟨Y, b, l', m⟩ := boundaries_nhds (v _ p.prop); obtain ⟨U, t, p', i⟩ := ConvexPatch.exists_near _ (l p.prop) (inter_mem (b.mem_nhds (l' (mem_singleton _))) (q0.mem_nhds (Qb p.prop))); exact ⟨U, t, p', i.trans inter_subset_right, boundaries_antitone (i.trans inter_subset_left) m⟩
 choose F a b d m using w; obtain ⟨s, h⟩ := c.elim_finite_subcover (fun i : K => interior (F i)) (fun _ => isOpen_interior) (fun p h => mem_iUnion.mpr ⟨⟨p, h⟩, mem_interior_iff_mem_nhds.mpr (b ⟨p, h⟩)⟩); let Z := ⋃ i ∈ s, F i; refine boundaries_antitone (show K ⊆ Z from h.trans ?_) ((detects_union_patches R k s F a) j ?_ x (cycles_antitone (show Z ⊆ Q from iUnion₂_subset fun i _ => d i) Qz) ?_)
 · exact iUnion₂_mono fun i _ => interior_subset
 · assumption
 intro p v; rcases mem_iUnion₂.mp v with ⟨i, a, u⟩; exact boundaries_antitone (singleton_subset_iff.mpr u) (m i)
lemma detects_finiteUnion {ι : Type*} (k : HasEuclideanAtlas X (n+1)) (s : Finset ι)
    (F : ι → Set X) (t : ∀ i, IsCompact (F i) ∧ ∃ f : EuclideanChart X (n+1), F i ⊆ range f.val) :
    DetectsBoundaries R n (⋃ i ∈ s, F i) := by
 classical
 induction s using Finset.induction with
 | empty => simpa using detects_empty R X n
 | insert i s h ih => obtain ⟨a, f, l⟩ := t i; rw [Finset.set_biUnion_insert]; have w : IsCompact (⋃ i ∈ s, F i) := s.isCompact_biUnion fun i _ => (t i).1; exact add R k a.isClosed w.isClosed (detects_compact_patch R k f a l) ih (detects_compact_patch R k f (a.inter w) (inter_subset_left.trans l))

/-- proof of stalk separation. -/
theorem detects_compact (k : HasEuclideanAtlas X (n+1)) (c : IsCompact K) :
    DetectsBoundaries R n K := by
 have v (p : K) : ∃ U : Set X, U ∈ 𝓝 p.val ∧ ∃ f : EuclideanChart X (n+1), ConvexPatch f U := by
   obtain ⟨f, h⟩ := k p; obtain ⟨Y, t, a, _⟩ := ConvexPatch.exists_near _ h univ_mem; exact ⟨Y, a, f, t⟩
 choose F a f t using v; obtain ⟨s, h⟩ := c.elim_finite_subcover (fun i => interior (F i)) (fun _ => isOpen_interior) (fun p h => mem_iUnion.mpr ⟨⟨p, h⟩, mem_interior_iff_mem_nhds.mpr (a ⟨p, h⟩)⟩)
 rw [show K= ⋃ i∈ s, K∩ F i from by simp_rw [← inter_iUnion]; apply Eq.symm; exact inter_eq_self_of_subset_left (h.trans (iUnion₂_mono (fun i _=> interior_subset)))] -- dependent!
 exact detects_finiteUnion R k s (fun i => K ∩ F i) (fun i => ⟨c.inter (t i).isCompact, f i, inter_subset_right.trans (t i).subset_chart⟩)

theorem subsingleton_above_dimension (k : HasEuclideanAtlas X (n+1)) (c : IsCompact K) (j : ℕ)
    (u : n+1<j) : Subsingleton (HomologyAt R X K j) := by
 cases j with
 | zero => omega
 | succ j => exact (void_iff ..).2 (cycles_le_boundaries R k (detects_compact R k c) (by omega))
end HomologyAt
end
end AlgebraicTopology.LocalHomology

end

end OAI
