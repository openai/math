module

public import OAI.GeometricTopology.NestedDecomposition.QuotientDiagram
public import OAI.GeometricTopology.BallPair.Shrinking

namespace OAI

@[expose] public section

namespace GeometricTopology.NestedDecomposition.ApproximationData
open Set Function Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking
open scoped NullDecomposition
set_option autoImplicit false
noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y] [MetricSpace Z]

lemma exists_uniform_margin (f : X → Z) (g : Y → Z) (c : Continuous f) (v : Continuous g)
    {N : Set (X×Y)} (o : IsOpen N) (u : {z | f z.1 = g z.2} ⊆ N) :
    ∃ ε > (0 : ℝ), ∀ x y, dist (f x) (g y) < ε → (x, y) ∈ N := by
  let W (x : X × Y) := dist (f x.1) (g x.2)
  obtain ⟨ε, b, h⟩ := Metric.mem_nhds_iff.mp (((o.isClosed_compl.isCompact.image
    (show Continuous W from (c.comp continuous_fst).dist (v.comp continuous_snd))).isClosed.isOpen_compl).mem_nhds
    (x := 0) (show 0 ∉ W '' Nᶜ from fun ⟨x, t, m⟩ => t (u (dist_eq_zero.mp m))))
  refine ⟨ε, b, fun x y k => ?_⟩; by_contra d
  exact h (show W (x, y) ∈ ball 0 ε from by simpa [W] using k) ⟨(x, y), d, rfl⟩

variable {G K U : Set X} {ι : Type*} {A : ι → Set X} {b : CompactGraph G K} (p : ApproximationData A U b)
variable [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]

/-- Particularly efficient to use the design between two copies of a sphere (OnePoint E⁴).
Here is a refinement result (down to an open relation in their product) which keeps *pointwise*
the chosen collar data. -/
theorem exists_fixed_homeomorph (n : ℕ) {s t R : Set X} (x : BallPair n s t) (h : sᶜ ⊆ R) (k : t ⊆ R)
    (c : IsClosed R) (m : Disjoint R (⋃ i, A i)) (f : ∀ x ∈ R, b.rel x x)
    {V : Set (X × X)} (o : IsOpen V) (u : ∀ x y, p.Corresponds x y → (x, y) ∈ V) :
    ∃ e : X ≃ₜ X, EqOn e id R ∧ ∀ x, (x,e x) ∈ V := by
  let S := p.modelQuotient '' R
  have C := (c.isCompact.image p.decomposition.cont).isClosed
  change IsClosed S at C
  have L : Disjoint S (nonsingletonFibers p.modelQuotient) := disjoint_left.mpr (by
    rintro _ ⟨x, v, rfl⟩ a; exact disjoint_left.mp m v ((p.singular_iff x).1 a))
  obtain ⟨ε, j, B⟩ := exists_uniform_margin p.modelQuotient p.ambientQuotient p.decomposition.cont p.cont o
    (fun z i => u z.1 z.2 ((p.paired_iff_quotients_eq z.1 z.2).2 i))
  obtain ⟨a, w, H⟩ := squeezes_shrink p.decomposition.projection_size p.decomposition.cont p.decomposition.surj (fun x i => by
    obtain ⟨x, rfl⟩ := p.decomposition.surj x
    obtain ⟨j, t⟩ := mem_iUnion.mp ((p.singular_iff x).1 i)
    rw [p.decomposition.fiber_eq t]; exact p.shrinkable j) C L.symm (ε/2) (half_pos j)
  have g (x) (i : x ∈ R) : a x = p.ambientQuotient x := (w x (mem_image_of_mem p.modelQuotient i)).trans (p.quotients_agree (f x i))
  have z (x) (i : x ∈ R) : p.ambientQuotient x ∈ S := by rw [← p.quotients_agree (f x i)]; exact mem_image_of_mem p.modelQuotient i
  have D : Disjoint (nonsingletonFibers p.ambientQuotient) S := L.symm.mono_left p.singular_subset
  have fc (T : Set X) (i : T ⊆ R) : p.ambientQuotient ⁻¹' (a '' T) = T := by
    ext x; constructor
    · rintro ⟨y, d, e⟩
      obtain rfl : y = x := Classical.byContradiction (fun s => disjoint_right.mp D (z y (i d))
        ⟨y, x, rfl, e.symm.trans (g y (i d)), s⟩)
      exact d
    intro x'; exact ⟨x, x', g x (i x')⟩
  have G (T : Set X) (i : T ⊆ R) : a '' T ⊆ S := by
    rintro _ ⟨x, u, rfl⟩; rw [g x (i u)]; exact z x (i u)
  obtain ⟨q, K, W⟩ := approximable_rel_of_decomposition p.ambientQuotient p.surjective_ambientQuotient p.cont p.null_fibers (p.nowhereDense_singular.mono p.singular_subset) C
    (A := a '' s) (B := a '' t) (by rw [← a.image_compl]; exact G sᶜ h) (G t k) D
    (by rw [fc _ k, show p.ambientQuotient ⁻¹' (a '' s) = s from compl_injective (by rw [← preimage_compl, ← a.image_compl, fc _ h])]
        exact x) (x.image a.continuous.continuousOn a.injective.injOn)
    (ε/2) (half_pos j)
  let E := a.trans q.symm
  refine ⟨E, fun x h => q.injective ((q.apply_symm_apply _).trans ((g x h).trans (K x (z x h)).symm)), fun x => ?_⟩
  apply B; apply lt_of_le_of_lt (dist_triangle_right _ _ (a x))
  have V' : q (E x) = a x := q.apply_symm_apply _
  exact (add_halves ε) ▸ add_lt_add (H x) (V' ▸ W (E x))

/-- Application criterion: confining a chosen compactum. -/
theorem exists_relative_displacement (n : ℕ) {s t R : Set X} (x : BallPair n s t) (h : sᶜ ⊆ R)
    (k : t ⊆ R)
    (c : IsClosed R) (m : Disjoint R (⋃ i, A i)) (f : ∀ x ∈ R, b.rel x x)
    {W D : Set X} (v : IsClosed W) (o : IsOpen D) (u : ∀ x ∈ W, ∀ y, p.Corresponds x y → y ∈ D) :
    ∃ e : X ≃ₜ X, EqOn e id R ∧ MapsTo e W D := by
  obtain ⟨e, l, r⟩ := p.exists_fixed_homeomorph n x h k c m f ((v.prod o.isClosed_compl).isOpen_compl)
    (fun x y p k => k.2 (u x k.1 y p))
  exact ⟨e, l, fun x m => Classical.byContradiction (fun h => r x ⟨m, h⟩)⟩

/-- Access to a boundary point identifies the entire fiber of the correspondence on a component of the complement. -/
theorem corresponds_iff_mem {s : X} {i} (d : s ∈ A i) {y : U} (t : y.val ∉ K) {z : U}
    (h : z ∈ closure (connectedComponentIn ((Subtype.val : U → X) ⁻¹' K)ᶜ y)) (l : b.rel s z.val) (x : X) :
    p.Corresponds x y.val ↔ x ∈ A i := by
  rw [p.paired_iff_quotients_eq, show p.ambientQuotient y.val = p.modelQuotient s from ((p.quotients_eq_iff_accesses d _).2 (Or.inr ⟨t, z, s, d, h, l⟩)).symm]
  exact p.index_pair d

end
end GeometricTopology.NestedDecomposition.ApproximationData

end

end OAI
