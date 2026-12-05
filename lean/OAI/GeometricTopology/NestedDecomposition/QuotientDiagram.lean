module

public import OAI.GeometricTopology.NestedDecomposition.Pockets
public import OAI.GeometricTopology.Shrinking.Collapse

/-! Approximation of two quotient maps by a homeomorphism relative to a prescribed region. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.NestedDecomposition
open Set Function Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
noncomputable section

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  {G : Set X} {K U : Set Y} {ι : Type*} {A : ι → Set X}

/-- NestedDecomposition data sufficient for BOTH crushing arguments. -/
structure ApproximationData (A : ι → Set X) (U : Set Y) {G : Set X} {K : Set Y}
    (b : CompactGraph G K) : Prop where
  openU : IsOpen U
  compl_subset : Kᶜ ⊆ U
  decomposition : NullDecomposition A
  shrinkable (i) : Shrinkable (A i)
  nontrivial (i) : (A i).Nontrivial
  cover_complement : Gᶜ ⊆ ⋃ i, A i
  meets_domain (i) : (A i ∩ G).Nonempty
  meets_exterior_closure (i) : (A i ∩ closure (closure (⋃ j, A j))ᶜ).Nonempty
  frontier_lift (x : X) (y : Y) (h : b.rel x y) : y ∈ frontier K ∩ U → x ∈⋃ i, A i
  connected : IsConnected ((Subtype.val : U → Y) ⁻¹' K)
  access (y : Y) (h : y ∈ K) (N : Set Y) (m : N∈𝓝 y) : ∀ᶠ z in 𝓝 y, ∀ e : z∉K,
    ∃ s : Set U, (⟨z, compl_subset e⟩ : U) ∈ s ∧ IsPreconnected s ∧ s ⊆ Subtype.val ⁻¹' N ∧
      (s ∩ (Subtype.val ⁻¹' K)).Nonempty
open scoped NullDecomposition

namespace ApproximationData
variable {b : CompactGraph G K} (p : ApproximationData A U b)

abbrev QuotientSpace := p.decomposition.QuotientSpace
abbrev modelQuotient := p.decomposition.q

omit [CompactSpace Y] [CompactSpace X] in
theorem index_pair {i : ι} {x y} (h : x ∈ A i) : p.modelQuotient y = p.modelQuotient x ↔ y ∈ A i := by
  change y ∈ p.modelQuotient ⁻¹' {p.modelQuotient x} ↔ _
  rw [p.decomposition.fiber_eq h]

omit [CompactSpace Y] [CompactSpace X] in
lemma singular_iff (x) : p.modelQuotient x ∈ nonsingletonFibers p.modelQuotient ↔ x ∈⋃ i, A i := by
  constructor
  · rintro ⟨y, z, a, r, m⟩
    obtain ⟨i, T, H⟩ := ((p.decomposition.eq y z).1 (a.trans r.symm)).resolve_left m
    exact mem_iUnion.mpr ⟨i, (p.index_pair T).1 a.symm⟩
  intro h; obtain ⟨i, t⟩ := mem_iUnion.mp h; obtain ⟨a, r, b, h, u⟩ := p.nontrivial i
  exact ⟨a, b, (p.index_pair t).mpr r, (p.index_pair t).mpr h, u⟩

def preimagePoint (y : Y) : G := if h : y ∈ K then b.map.symm ⟨y, h⟩ else
  b.map.symm ⟨p.connected.1.choose.val, p.connected.1.choose_spec⟩

omit [CompactSpace X] [CompactSpace Y] in
theorem preimage_eq {x y} (h : b.rel x y) : (p.preimagePoint y).val = x := by
  unfold preimagePoint; rw [dite_eq_left (b.mem_target h)]
  let Y := (⟨y, b.mem_target h⟩ : K)
  apply b.unique_left _ h
  change b.rel (b.map.symm Y).val Y.val
  nth_rw 2 [← b.map.apply_symm_apply Y]; exact b.graph_map (b.map.symm Y)

def preliminaryQuotient (y : Y) : p.QuotientSpace := p.modelQuotient (p.preimagePoint y).val

omit [CompactSpace X] [CompactSpace Y] in
theorem quotient_eq_of_graph {x y} (h : b.rel x y) :
    p.preliminaryQuotient y = p.modelQuotient x := by rw [preliminaryQuotient, p.preimage_eq h]

omit [CompactSpace X] [CompactSpace Y] in
theorem null_restrictedFibers : HasNullFibers (K.domRestrict p.preliminaryQuotient) := by
  let := isCompact_iff_compactSpace.mp b.dom_compact
  intro ε h
  obtain ⟨δ, q, v⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    b.map.continuous) ε h
  refine (p.decomposition.projection_size δ q).subset ?_
  rintro z ⟨y, l, a, r, h⟩; obtain ⟨y, rfl⟩ := b.map.surjective y; obtain ⟨l, rfl⟩ := b.map.surjective l
  exact ⟨y.val, l.val, (p.quotient_eq_of_graph (b.graph_map y)).symm.trans a, (p.quotient_eq_of_graph (b.graph_map l)).symm.trans r,
    le_of_not_gt (fun t => not_lt_of_ge h (v (show dist y l<δ from t)))⟩

omit [CompactSpace Y] [CompactSpace X] in
lemma frontier_subset_singular : p.preliminaryQuotient ''
    (frontier K ∩ U) ⊆ nonsingletonFibers p.modelQuotient := by
  rintro _ ⟨y, h, rfl⟩; obtain ⟨x, t⟩ := b.target_iff.mpr (b.ran_compact.isClosed.frontier_subset h.1)
  rw [p.quotient_eq_of_graph t]; exact (p.singular_iff x).2 (p.frontier_lift x y t h)

omit [CompactSpace Y] in
theorem accessibleFibers : AccessibleFibers p.preliminaryQuotient K U := {
  closed := b.ran_compact.isClosed
  cont := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (p.decomposition.cont.comp (continuous_subtype_val.comp b.map.symm.continuous)).congr
    intro y; obtain ⟨x, rfl⟩ := b.map.surjective y;
    change p.modelQuotient (b.map.symm (b.map x)).val = _; rw [Homeomorph.symm_apply_apply]; exact (p.quotient_eq_of_graph (b.graph_map x)).symm
  countable_frontier := (p.decomposition.projection_size.countable).mono p.frontier_subset_singular
  openU := p.openU
  compl_subset := p.compl_subset
  connected := p.connected
  access := p.access }

-- common quotient projection and its exact relative fibers
variable [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
def ambientQuotient := p.accessibleFibers.proj

omit [CompactSpace Y] in
@[simp] theorem cont : Continuous p.ambientQuotient := p.accessibleFibers.continuous

theorem null_fibers : HasNullFibers p.ambientQuotient :=
    p.accessibleFibers.null_fibers p.null_restrictedFibers

omit [CompactSpace Y] in
theorem quotients_agree {x y} (h : b.rel x y) : p.modelQuotient x = p.ambientQuotient y :=
  ((p.accessibleFibers.use_proj y (b.mem_target h)).trans (p.quotient_eq_of_graph h)).symm

def IsAccessible (y : Y) (i : ι) : Prop := (∃ x ∈ A i, b.rel x y) ∨
  (∃ e : y ∉ K, ∃ z : U, ∃ x ∈ A i,
    z ∈ closure (connectedComponentIn ((Subtype.val : U → Y) ⁻¹' K)ᶜ ⟨y, p.compl_subset e⟩) ∧ b.rel x z.val)

omit [CompactSpace Y] in
theorem quotients_eq_iff_accesses {x : X} {i} (t : x ∈ A i) (y) :
    p.modelQuotient x = p.ambientQuotient y ↔ p.IsAccessible y i := by
  constructor
  · intro v; by_cases d : y ∈ K
    · obtain ⟨b, j⟩ := b.target_iff.mpr d
      exact Or.inl ⟨b, (p.index_pair t).1 ((p.quotients_agree j).trans v.symm), j⟩
    obtain ⟨z, a, k⟩ := p.accessibleFibers.exists_contact ⟨y, p.compl_subset d⟩ d
    obtain ⟨u, c⟩ := b.target_iff.mpr a
    exact Or.inr ⟨d, z, u, (p.index_pair t).1
      ((p.quotient_eq_of_graph c).symm.trans ((p.accessibleFibers.projection_value (x := ⟨y, p.compl_subset d⟩) d k a).symm.trans v.symm)), k, c⟩
  rintro (⟨u, h, r⟩|⟨d, w, u, h, H, k⟩); exact ((p.index_pair h).2 t).trans (p.quotients_agree r)
  exact ((p.index_pair h).2 t).trans ((p.quotient_eq_of_graph k).symm.trans
    (p.accessibleFibers.projection_value (x := ⟨y, _⟩) d H (b.mem_target k)).symm)

omit [CompactSpace Y] in
theorem mem_singular {y} (e : y ∉ K) :
    p.ambientQuotient y ∈ nonsingletonFibers p.modelQuotient :=
    p.frontier_subset_singular (p.accessibleFibers.image_frontier (x := ⟨_, p.compl_subset e⟩) e)

omit [CompactSpace Y] in
theorem mem_graph_of_unique {x : X} (m : x ∉ ⋃ i, A i) {y}
    (g : p.modelQuotient x = p.ambientQuotient y) : b.rel x y := by
  have d := mt (p.singular_iff _).1 m
  obtain ⟨z, u⟩ := b.target_iff.mpr (Classical.byContradiction (fun e => d (g.symm ▸ p.mem_singular e)))
  rw [show x = z from Classical.byContradiction fun t => d ⟨x, z, rfl, (p.quotients_agree u).trans g.symm, t⟩]; exact u

/-- Point relation defined by design geometry, with access along pockets, no quotient map in the
statement. -/
def Corresponds (x : X) (y : Y) := b.rel x y ∨ ∃ i, x ∈ A i ∧ p.IsAccessible y i

omit [CompactSpace Y] in
theorem paired_iff_quotients_eq (x y) :
    p.Corresponds x y ↔ p.modelQuotient x = p.ambientQuotient y := by
  refine ⟨fun h => h.elim (p.quotients_agree (x := x) (y := y)) (fun ⟨i, d, h⟩ => (p.quotients_eq_iff_accesses d y).2 h), fun h => ?_⟩
  by_cases k : x ∈ ⋃ i, A i
  · obtain ⟨x, m⟩ := mem_iUnion.mp k; exact Or.inr ⟨x, m, (p.quotients_eq_iff_accesses m _).1 h⟩
  exact Or.inl (p.mem_graph_of_unique k h)

omit [CompactSpace Y] in
theorem surjective_ambientQuotient : Surjective p.ambientQuotient := by
  intro x; obtain ⟨x, rfl⟩ := p.decomposition.surj x
  by_cases k : x ∈ G
  · obtain ⟨y, a⟩ := b.source_iff.mpr k; exact ⟨y, (p.quotients_agree a).symm⟩
  obtain ⟨i, t⟩ := mem_iUnion.mp (p.cover_complement k)
  obtain ⟨z, d, m⟩ := p.meets_domain i; obtain ⟨y, j⟩ := b.source_iff.mpr m; exact ⟨y, ((p.quotients_eq_iff_accesses t _).2 (Or.inl ⟨z, d, j⟩)).symm⟩

omit [CompactSpace Y] in
theorem singular_subset : nonsingletonFibers p.ambientQuotient ⊆ nonsingletonFibers p.modelQuotient := by
  rintro z ⟨x, y, h, k, e⟩; obtain ⟨z, rfl⟩ := p.decomposition.surj z
  by_contra d
  exact e (b.unique_right (p.mem_graph_of_unique (mt (p.singular_iff z).2 d) h.symm) (p.mem_graph_of_unique (mt (p.singular_iff z).2 d) k.symm))

omit [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [CompactSpace Y] in
theorem nowhereDense_singular : IsNowhereDense (nonsingletonFibers p.modelQuotient) := by
  let T := ⋃ i, A i
  have g : p.modelQuotient '' T = nonsingletonFibers p.modelQuotient := by
    ext x; constructor
    · rintro ⟨y, h, rfl⟩; exact (p.singular_iff y).2 h
    intro h; obtain ⟨y, e⟩ := p.decomposition.surj x; exact ⟨y, (p.singular_iff y).1 ((show x = p.modelQuotient y from e.symm) ▸ h), e⟩
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro x h k; obtain ⟨y, f, rfl⟩ := subset_of_eq g.symm h; obtain ⟨i, j⟩ := mem_iUnion.mp f
  obtain ⟨a, f, F⟩ := p.meets_exterior_closure i
  have v := (p.index_pair j).2 f
  obtain ⟨z, d, m⟩ := mem_closure_iff_nhds.mp F (p.modelQuotient ⁻¹' closure (nonsingletonFibers p.modelQuotient))
    (p.decomposition.cont.continuousAt.preimage_mem_nhds ((show p.decomposition.q y = p.decomposition.q a from v.symm) ▸ k))
  have t : p.modelQuotient z ∈ closure (p.modelQuotient '' T) := g.symm ▸ (show p.modelQuotient z ∈ closure (nonsingletonFibers p.modelQuotient) from d)
  obtain ⟨w, c, e⟩ := (p.decomposition.cont.isClosedMap.closure_image_subset T) t
  obtain rfl : w = z := ((p.decomposition.eq w z).1 e).resolve_right (fun ⟨i, t, u⟩ => m
    (subset_closure (mem_iUnion.mpr ⟨i, u⟩)))
  exact m c

/-- Simultaneously approximate; there is no need for general position between singular sets
in *both* projections. The target of both projections is itself a ball, deduced using purely
favorable-half evidence. -/
theorem exists_relative_approximation (n : ℕ) (bX : Set X) (bY : Set Y) (v : BallPair n univ bX)
    (w : BallPair n univ bY)
    (R : Set X) (i : bX ⊆ R) (c : IsClosed R) (l : Disjoint R (⋃ j, A j))
    (g : bY ⊆ K) (a : b.Matches bX bY) (V : Set (X×Y)) (o : IsOpen V)
    (m : ∀ x y, p.Corresponds x y → (x, y) ∈ V) :
    ∃ h : X ≃ₜ Y, (∀ x, (x,h x) ∈ V) ∧ ∀ x∈R, b.rel x (h x) := by
  let S := p.modelQuotient '' R
  have H x (h : x ∈ R) : x ∉ ⋃ i, A i := disjoint_left.mp l h
  have C : Disjoint (nonsingletonFibers p.modelQuotient) S := disjoint_right.mpr (by
    rintro y ⟨x, r, rfl⟩ k; exact H x r ((p.singular_iff x).1 k))
  have W : ApproximableByHomeomorphisms p.modelQuotient S := squeezes_shrink p.decomposition.projection_size p.decomposition.cont p.decomposition.surj
    (fun u h => by
      obtain ⟨x, rfl⟩ := p.decomposition.surj u
      obtain ⟨i, k⟩ := mem_iUnion.mp ((p.singular_iff x).1 h)
      rw [p.decomposition.fiber_eq k]; exact p.shrinkable i)
    (K := S) (c.isCompact.image p.decomposition.cont).isClosed
    C
  have L (x) (h : x ∈ R) : x ∈ G := Classical.byContradiction (fun t => H x h (p.cover_complement t))
  let bZ := p.modelQuotient '' bX
  let N (x : X×Y) := dist (p.modelQuotient x.1) (p.ambientQuotient x.2)
  have D (x) (h : x ∈ bX) : p.modelQuotient x ∈ S := mem_image_of_mem p.modelQuotient (i h)
  obtain ⟨ε, q, u⟩ : ∃ ε > (0 : ℝ), ball 0 ε ⊆ (N '' Vᶜ)ᶜ := Metric.mem_nhds_iff.mp
    ((o.isClosed_compl.isCompact.image ( (p.decomposition.cont.comp continuous_fst).dist
      (p.cont.comp continuous_snd))).isClosed.isOpen_compl.mem_nhds (x := 0) (show 0 ∉ N '' Vᶜ from
      fun ⟨⟨x, y⟩, b, r⟩ => b (m x y ((p.paired_iff_quotients_eq x y).2 (dist_eq_zero.mp r)))))
  obtain ⟨k, E, F⟩ := W (ε/2) (half_pos q)
  have s : k '' bX = bZ := image_congr (fun x v => E _ (D x v))
  have U' : BallPair n univ bZ := by
    have b := v.image k.continuous.continuousOn k.injective.injOn
    rwa [image_univ, k.surjective.range_eq, s] at b
  let Q' : QuotientWithNullFibers bY bZ := {
    q := p.ambientQuotient
    surj := p.surjective_ambientQuotient
    cont := p.cont
    boundary_singleton := C.symm.mono (image_mono i) p.singular_subset
    boundary_preimage := by
      ext y
      constructor
      · rintro ⟨z, k, d⟩; exact (a (p.mem_graph_of_unique (H z (i k)) d)).1 k
      intro x; obtain ⟨z, u⟩ := b.target_iff.mpr (g x); exact ⟨z, (a u).2 x, p.quotients_agree u⟩
    null_fibers := p.null_fibers
    nowhereDense := IsNowhereDense.mono p.singular_subset p.nowhereDense_singular }
  obtain ⟨t, M, m'⟩ := ball_to_ball w U' Q' (K := S) (c.isCompact.image p.decomposition.cont).isClosed
    (C.mono_left p.singular_subset) (ε/2) (half_pos q)
  let T := k.trans t.symm
  have f (x) : t (T x) = k x := t.apply_symm_apply (k x)
  refine ⟨T, fun x => ?_, fun x r => ?_⟩
  · by_contra d
    apply u (a := N (x, T x)) _ ⟨(x, T x), d, rfl⟩
    apply mem_ball_zero_iff.mpr; simp only [Real.norm_eq_abs, N, abs_of_nonneg dist_nonneg]
    have j : dist (p.ambientQuotient (T x)) (k x) < ε/2 := by
      rw [← f x]; exact m' (T x)
    exact lt_of_le_of_lt (dist_triangle_right _ _ (k x)) ((add_halves ε) ▸ add_lt_add (F x) j)
  obtain ⟨y, e⟩ := p.surjective_ambientQuotient (p.modelQuotient x)
  have d : p.modelQuotient x ∈ S := mem_image_of_mem p.modelQuotient r
  have e' : Q'.q y = p.modelQuotient x := e
  exact p.mem_graph_of_unique (H x r) ((show y = T x from t.injective (((M _ (e'.symm ▸ d)).trans e').trans
    ((f x).trans (E x d)).symm)) ▸ e.symm)
end ApproximationData
end
end GeometricTopology.NestedDecomposition

end

end OAI
