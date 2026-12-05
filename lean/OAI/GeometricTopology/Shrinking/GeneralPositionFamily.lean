module

public import OAI.GeometricTopology.Shrinking.Stars
public import OAI.GeometricTopology.Shrinking.Layers
public import OAI.GeometricTopology.AmbientIsotopy.CompactSupport

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric

set_option autoImplicit false
noncomputable section

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
  {ι : Type} {f : X → Y} {A : Set X}

omit [CompactSpace Y] in
lemma modify_quotient (v : IsEmbedding f) (h : X → X) (c : Continuous h) {U : Set X}
    (o : IsOpen (f '' U)) (k : EqOn h id Uᶜ) :
    ∃ e : Y → Y, Continuous e ∧ (∀ x, e (f x) = f (h x)) ∧ EqOn e id (f '' U)ᶜ := by
  classical
  let e (y : Y) := if w : y ∈ range f then f (h (v.toHomeomorph.symm ⟨y, w⟩)) else y
  have i (x) : e (f x) = f (h x) := by unfold e; simp
  have a : EqOn e id (f '' U)ᶜ := by
    intro x u; by_cases t : x ∈ range f
    · obtain ⟨y, rfl⟩ := t; rw [i, k (show y ∉ U from mt (mem_image_of_mem _) u)]; rfl
    exact dite_eq_right t
  refine ⟨e,?_, i, a⟩
  apply continuousOn_univ.mp
  rw [show (univ : Set Y) = range f ∪ (f '' U)ᶜ from (eq_univ_of_forall (fun x => by
    by_cases w : x ∈ f '' U; exact Or.inl (image_subset_range _ _ w); exact Or.inr w)).symm]
  refine ContinuousOn.union_of_isClosed ?_ (continuous_id.continuousOn.congr a)
    (v.continuous.isClosedEmbedding v.injective).isClosed_range o.isClosed_compl
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (v.continuous.comp (c.comp v.toHomeomorph.symm.continuous)).congr
  rintro ⟨x, h⟩; dsimp [Set.domRestrict, e]; rw [dite_eq_left h]

omit [CompactSpace Y] in
/-- Transfer out of a compact tile with a genuine neighborhood. -/
theorem Collapsible.local_of (v : IsEmbedding f) (a : IsCompact A) (b : A.Nonempty) {U : Set X}
    (i : A ⊆ U) (c : IsOpen (f '' U)) (p : Collapsible A) : Collapsible (f '' A) := by
  intro C h K u ε e
  have D : DisjointNullFamily A ((f ⁻¹' ·) '' C) := by
    constructor
    · rintro _ ⟨g, t, rfl⟩; exact ((h.compact_sets g t).isClosed.preimage v.continuous).isCompact
    · rintro _ ⟨g, t, rfl⟩; exact disjoint_left.mpr (fun x w u => disjoint_left.mp (h.disjoint_target g t) w
        (mem_image_of_mem _ u))
    intro b k
    have : CompactSpace (range f) := v.toHomeomorph.compactSpace
    obtain ⟨b, u, m⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
      v.toHomeomorph.symm.continuous) b k
    refine ((h.null b u).image (f ⁻¹' ·)).subset ?_
    rintro x ⟨⟨x, k, rfl⟩, l⟩
    refine ⟨x, ⟨k, fun i => l ?_⟩, rfl⟩
    intro a c b' d
    simpa using m (show dist (v.toHomeomorph a) (v.toHomeomorph b') < b from i _ c _ d)
  let V := interior K ∩ f '' U
  obtain ⟨δ, P, Q⟩ := (a.image v.continuous).exists_thickening_subset_open
    (show IsOpen V from isOpen_interior.inter c) (subset_inter (subset_interior_iff_mem_nhdsSet.mpr u)
      (image_mono i))
  obtain ⟨η, e1, e2⟩ := DisjointNullFamily.uniform_distance_bound (a.image v.continuous) (b.image f) h P
  let S := thickening η (f '' A) ∩ V
  have k : IsOpen S := isOpen_thickening.inter (isOpen_interior.inter c)
  have W : f '' (f ⁻¹' S) = S := image_preimage_eq_of_subset
    (inter_subset_right.trans (inter_subset_right.trans (image_subset_range _ _)))
  obtain ⟨r, t, B⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous v.continuous) ε e
  have o : IsOpen (f '' (f ⁻¹' S)) := W.symm ▸ k
  obtain ⟨q, j, Q', I', g⟩ := p _ D _ ((k.preimage v.continuous).mem_nhdsSet.mpr
    (show A ⊆ f ⁻¹' S from fun x u => (subset_inter (self_subset_thickening e1 _) ((self_subset_thickening P _).trans Q))
      (mem_image_of_mem f u))) r t
  obtain ⟨R, H, m, f'⟩ := modify_quotient v q j.cont o I'
  rw [W] at f'
  have near (x : Y) (w : x ∉ range f) : x ∉ S := fun k => w (image_subset_range _ _ (W.symm ▸ k))
  have all (x : Y) : R x ∈ range f ↔ x ∈ range f := by
    by_cases t : x ∈ range f
    · obtain ⟨y, rfl⟩ := t; rw [m]; simp
    rw [show R x = x from f' (near x t)]
  have T : S ⊆ K := inter_subset_right.trans (inter_subset_left.trans interior_subset)
  refine ⟨R, ⟨H,?_,?_⟩, ?_, f'.mono (compl_subset_compl.mpr T),?_⟩
  · intro y; by_cases i : y ∈ range f
    · obtain ⟨z, rfl⟩ := i; obtain ⟨x, rfl⟩ := j.surjective z; exact ⟨f x, m x⟩
    exact ⟨y, f' (near y i)⟩
  · intro x y
    by_cases a : x ∈ range f
    · by_cases d : y ∈ range f
      · obtain ⟨z, rfl⟩ := a; obtain ⟨u, rfl⟩ := d; rw [m, m, v.injective.eq_iff, j.fiber_eq_iff, v.injective.eq_iff]
        simp_rw [v.injective.mem_set_image]
      have i : R y ∉ range f := mt (all y).1 d
      refine iff_of_false (fun g => i (g ▸ (all x).2 a)) ?_
      rintro (rfl|p); exact d a; exact d (image_subset_range _ _ p.2)
    by_cases d : y ∈ range f
    · have i : R x ∉ range f := mt (all x).1 a
      refine iff_of_false (fun g => i (g.symm ▸ (all y).2 d)) ?_
      rintro (rfl|p); exact a d; exact a (image_subset_range _ _ p.1)
    rw [f' (near _ a), f' (near _ d)]; exact (or_iff_left (fun t => a (image_subset_range _ _ t.1))).symm
  · intro ε h
    obtain ⟨δ, t, j⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous v.continuous) ε h
    obtain ⟨w, k, r⟩ := Q' δ t
    obtain ⟨p, i, v⟩ := AmbientIsotopy.extend_supported (v.continuous.isClosedEmbedding v.injective) o
      (AmbientIsotopy.constant w) (fun x u y => k u)
    refine ⟨p.move 0, fun x t => v x (W.symm ▸ notMem_subset T t) 0, fun x => ?_⟩
    by_cases an : x ∈ range f
    · obtain ⟨x, rfl⟩ := an; rw [m, i]; exact j (r x)
    rw [v x (W.symm ▸ near x an) 0, f' (near x an)]; simpa
  intro u h
  by_cases d : Disjoint S u; exact Or.inr (f'.mono (fun x h => disjoint_right.mp d h))
  obtain ⟨z, t, v⟩ := Set.not_disjoint_iff.mp d
  have l (x) (u' : x ∈ u) : x ∈ range f :=
    image_subset_range _ _ (Q ((mem_thickening_iff_infDist_lt (b.image f)).mpr
    (e2 u h z v ((mem_thickening_iff_infDist_lt (b.image f)).1 t.1) x u'))).2
  rcases g _ (mem_image_of_mem (f ⁻¹' ·) h) with i|i
  · refine Or.inl (fun x v y w => ?_); obtain ⟨x, rfl⟩ := l x v; obtain ⟨y, rfl⟩ := l y w; rw [m, m]; exact B (i x v y w)
  refine Or.inr (fun x u => ?_); obtain ⟨x, rfl⟩ := l x u; rw [m, i u]; rfl

/-- A recursively squeezable program with starlike initial pieces. The tile used in `spine`
is a genuine neighborhood of the compactum on the required side. `step` uses an actual quotient
homeomorphic presentation `q` with its *specified topology*, not any metric making copies
convenient. -/
inductive IteratedStar : ∀ (X : Type) [MetricSpace X] [CompactSpace X], Set X → Prop
| spine {X : Type} [MetricSpace X] [CompactSpace X] {n : ℕ} {c : Set (Ball (CoordinateSpace n))} (s : RadiallyClosed c) (h : c ⊆ rimᶜ)
    (p : Ball (CoordinateSpace n) → X) (i : IsEmbedding p)
    (v : IsOpen (p '' rimᶜ)) : IteratedStar X (p '' c)
| step {X : Type} [MetricSpace X] [CompactSpace X] {Y : Type} [MetricSpace Y] [CompactSpace Y] {A B : Set X} {q : X → Y}
    (b : A ⊆ B) (h : IsCompact B) (p : CollapsesExactly A q) (v : IteratedStar X A) (s : IteratedStar Y (q '' B)) :
    IteratedStar X B

theorem IteratedStar.collapsible (p : IteratedStar X A) : Collapsible A := by
  induction p with
  | spine s h p i v => exact Collapsible.local_of i s.compact ⟨_, s.zero⟩ h v (s.collapsible h)
  | step b h p v s c d => exact Collapsible.layer b p c d

theorem relative_approximation (c : Continuous f) (s : Surjective f) (p : HasNullFibers f)
    (v : ∀ y ∈ nonsingletonFibers f, IteratedStar X (f ⁻¹' {y}))
    {K : Set Y} (k : IsClosed K) (h : Disjoint (nonsingletonFibers f) K) : ApproximableByHomeomorphisms f K :=
  squeezes_shrink p c s (fun y p => (v y p).collapsible.shrinkable) k h

end
end GeometricTopology.Shrinking

end

end OAI
