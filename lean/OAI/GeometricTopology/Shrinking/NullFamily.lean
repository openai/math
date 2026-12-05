module

public import OAI.GeometricTopology.Shrinking.BingCriterion

/-! Local shrinking and collapse maps with control of the other sets in a null family. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking

/-!
HasNullFibers collections and shrinking. Include an aid to *proving* elements squeezable through
finite filtrations with controlled stratum collapses. Cf. Ancel's squashability
argument. All levels here refer to homeo control, not merely shape or fundamental group.
-/
open Set Function Topology TopologicalSpace Filter Metric
set_option autoImplicit false
noncomputable section

variable {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 {f : X → Y} {A B U : Set X} {C : Set (Set X)} {h : X → X}

def HasSmallImage (δ : ℝ) (f : X → Y) (A : Set X) := ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) < δ
def SmallOrFixed (δ : ℝ) (f : X → X) (A : Set X) := HasSmallImage δ f A ∨ EqOn f id A

structure DisjointNullFamily (A : Set X) (S : Set (Set X)) : Prop where
  compact_sets (u) : u ∈ S → IsCompact u
  disjoint_target (u) : u ∈ S → Disjoint u A
  null (δ : ℝ) : 0 < δ → {u | u ∈ S ∧ ¬HasSmallImage δ id u}.Finite

namespace DisjointNullFamily
variable (a : DisjointNullFamily A C) {f g : X → X} {δ : ℝ}

include a in
/-- Choose an open room to squeeze where every touched member is already small (in the original
metric). Nothing to do with staying *away* from a limit point of the collection. -/
theorem exists_small_neighborhood (d : 0 < δ) (u : U ∈ 𝓝ˢ A) : ∃ V ∈ 𝓝ˢ A, IsOpen V ∧ V ⊆ U ∧
    ∀ u ∈ C, ¬Disjoint V u → HasSmallImage δ id u := by
  let V := (⋃ v ∈ {u : Set X | u ∈ C ∧ ¬HasSmallImage δ id u}, v)ᶜ
  have h : IsOpen V := ((a.null δ d).isCompact_biUnion (fun i h => a.compact_sets _ h.1)).isClosed.isOpen_compl
  have i : A ⊆ V := by
    rintro x z v; obtain ⟨u, i⟩ := mem_iUnion.mp v; obtain ⟨b, q⟩ := mem_iUnion.mp i
    exact disjoint_left.mp (a.disjoint_target u b.1) q z
  refine ⟨V ∩ interior U, inter_mem (h.mem_nhdsSet.mpr i) (isOpen_interior.mem_nhdsSet.mpr (subset_interior_iff_mem_nhdsSet.mpr u)),
    h.inter isOpen_interior, inter_subset_right.trans interior_subset, fun s k g => ?_⟩
  by_contra n
  exact g (disjoint_left.mpr (fun x t u => t.1 (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨⟨k, n⟩, u⟩⟩)))
end DisjointNullFamily

/-- Exact collapse kernel. -/
structure CollapsesExactly (A : Set X) (f : X → Y) : Prop where
  cont : Continuous f
  surjective : Surjective f
  fiber_eq_iff (x y : X) : f x = f y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)

def ApproximableRel (U : Set X) (f : X → X) := ∀ ε > (0:ℝ), ∃ p : X ≃ₜ X,
  EqOn p id Uᶜ ∧ ∀ x, dist (p x) (f x) < ε

/-- Shrinking this element and *control all the rest*. We don't need the control collection
to be a full decomposition. -/
def Shrinkable (A : Set X) : Prop := ∀ (C : Set (Set X)), DisjointNullFamily A C →
  ∀ U, U ∈ 𝓝ˢ A → ∀ ε > 0, ∃ p : X ≃ₜ X,
    EqOn p id Uᶜ ∧ HasSmallImage ε p A ∧ ∀ u ∈ C, SmallOrFixed ε p u

def Collapsible (A : Set X) : Prop := ∀ (C : Set (Set X)), DisjointNullFamily A C → ∀ U, U ∈ 𝓝ˢ A →
  ∀ ε > 0, ∃ f : X → X,
    CollapsesExactly A f ∧ ApproximableRel U f ∧ EqOn f id Uᶜ ∧ ∀ u ∈ C, SmallOrFixed ε f u

lemma Collapsible.shrinkable (p : Collapsible A) : Shrinkable A := by
  intro C h U u ε v; let t := ε/3
  have s : 0 < t := by unfold t; linarith
  obtain ⟨V, V0,-, c, d⟩ := h.exists_small_neighborhood s u
  obtain ⟨f, k, e, l, m⟩ := p C h V V0 t s
  obtain ⟨g, b, r⟩ := e t s
  have H (u : Set X) (d : HasSmallImage t f u) : HasSmallImage ε g u := fun x h y k => by
    have l := dist_triangle_right (g x) (g y) (f x); have i := dist_triangle_right (g y) (f x) (f y)
    have a := r x; have b := r y; have c := d x h y k; dsimp only [t] at *; linarith
  refine ⟨g, b.mono (compl_subset_compl.mpr c), H _ (fun x h y k' => ?_), fun x q => ?_⟩
  · rw [(k.fiber_eq_iff x y).mpr (Or.inr ⟨h, k'⟩), dist_self]; exact s
  by_cases w : Disjoint V x; exact Or.inr (b.mono fun y v => (disjoint_right.mp w v))
  refine Or.inl (H _ ((m _ q).elim id (fun e => fun y v z u => ?_)))
  rw [e v, e u]; exact d _ q w y v z u

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z]

omit [CompactSpace X] in
lemma paste_supported_homeomorphisms {p : ι → (X ≃ₜ X)} [Finite ι] {U : ι → Set X}
    (h : Pairwise (Disjoint on U))
    (b : ∀ i, EqOn (p i) id (U i)ᶜ) : ∃ q : X ≃ₜ X, EqOn q id (⋃ i, U i)ᶜ ∧ ∀ i, EqOn q (p i) (U i) := by
  classical
  have H (S : Finset ι) : ∃ q : X ≃ₜ X, EqOn q id (⋃ i∈S, U i)ᶜ ∧ ∀ i ∈ S, EqOn q (p i) (U i) := by
    induction S using Finset.induction with
    | empty => exact ⟨Homeomorph.refl _, fun x _ => rfl, by simp⟩
    | insert i s e t =>
      obtain ⟨q, k, d⟩ := t
      refine ⟨q.trans (p i), fun x a => ?_, fun j u x a => ?_⟩
      · rw [Homeomorph.trans_apply, k (show x ∉ ⋃ j ∈ s, U j from ?_)]
        · exact b i (show x ∉ U i from fun t => a (mem_iUnion.mpr ⟨i,
            mem_iUnion.mpr ⟨Finset.mem_insert_self i s, t⟩⟩))
        intro n; apply a; obtain ⟨j, t⟩ := mem_iUnion.mp n; obtain ⟨v, z⟩ := mem_iUnion.mp t
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem v, z⟩⟩
      rcases Finset.mem_insert.mp u with rfl|u
      · rw [Homeomorph.trans_apply, k (show x ∉ ⋃ j ∈ s, U j from ?_)]; rfl
        intro t; obtain ⟨u, t⟩ := mem_iUnion.mp t; obtain ⟨v, z⟩ := mem_iUnion.mp t
        exact disjoint_left.mp (h (show j ≠ u by rintro rfl; contradiction)) a z
      rw [Homeomorph.trans_apply, d j u a]; apply b; intro t
      exact disjoint_left.mp (h (show i ≠ j by rintro rfl; contradiction)) t
        ((onto_self (p j) (b j) _).mpr a)
  cases nonempty_fintype ι
  simpa using H Finset.univ

omit [CompactSpace Y] in
lemma otherFibers (c : HasNullFibers f) (v : Continuous f) (y : Y) :
    DisjointNullFamily (f ⁻¹' {y}) ((fun z : Y => f ⁻¹' {z}) '' {y}ᶜ) := by
  let b (z : Y) := f ⁻¹' {z}
  constructor
  · rintro x ⟨z, f, rfl⟩; exact (isClosed_singleton.preimage v).isCompact
  · rintro x ⟨z, u, rfl⟩; refine disjoint_left.mpr (fun a h k => ?_); exact u ((show f _ = z from h).symm.trans k)
  intro δ h
  refine Finite.subset ((c δ h).image b) ?_
  rintro a ⟨⟨z, i, rfl⟩, n⟩
  refine ⟨z,?_, rfl⟩
  by_contra! m; apply n; exact fun x a y b => lt_of_not_ge (fun h => m ⟨x, y, a, b, h⟩)

theorem squeezes_shrink (c : HasNullFibers f) (v : Continuous f) (s : Surjective f)
    (p : ∀ y ∈ nonsingletonFibers f, Shrinkable (f ⁻¹' {y}))
    {K : Set Y} (k : IsClosed K) (h : Disjoint (nonsingletonFibers f) K) : ApproximableByHomeomorphisms f K := by
  apply BingCondition.approximable s v; intro ε e
  let Z : Set Y := largeFibers f ε
  have z : Z.Finite := c _ e
  obtain ⟨U, H, L⟩ := z.t2_separation
  let N (y : Z) := (ball y.val (ε/2) ∩ Kᶜ) ∩ U y.val
  have b (y : Z) : IsOpen (N y) := (isOpen_ball.inter k.isOpen_compl).inter (H _).2
  have W (y : Z) : y.val ∈ N y := ⟨⟨mem_ball_self (half_pos e), disjoint_left.mp h (big_sub e y.prop)⟩, (H _).1⟩
  choose q a T r using fun y : Z => p y.val (big_sub e y.prop) _ (otherFibers c v _) (f ⁻¹' N y)
    (((b y).preimage v).mem_nhdsSet.mpr (preimage_mono (singleton_subset_iff.mpr (W y)))) ε e
  have R : Pairwise (Disjoint on N) := fun i j h => Disjoint.mono inter_subset_right inter_subset_right
      (L i.prop j.prop (mt Subtype.ext h))
  have : Finite ↥Z := z
  obtain ⟨Q, S, c⟩ := paste_supported_homeomorphisms (p := q) (U := fun y : Z => f ⁻¹' N y) (fun _ _ h => Disjoint.preimage _ (R h)) a
  refine ⟨Q, fun x h => ?_, fun x => ?_, fun x y e' => ?_⟩
  · exact S (show x ∉ ⋃ z, _ from fun m => by
      obtain ⟨z, f⟩ := mem_iUnion.mp m; exact f.1.2 h)
  · by_cases b : x ∈ ⋃ z, f ⁻¹' N z
    · obtain ⟨i, t⟩ := mem_iUnion.mp b; rw [c i t]
      have a : f (q i x) ∈ N i := (onto_self (q i) (a i) _).mpr t
      have d := (show dist (f x) i.val < ε/2 from t.1.1)
      have u := (show dist (f (q i x)) i.val < ε/2 from a.1.1)
      linarith [dist_triangle_right (f x) (f (q i x)) i.val]
    rw [S b]; simpa using e
  by_cases rF : f y ∈ Z
  · let i : Z := ⟨_, rF⟩
    rw [c i (show f x ∈ N i from e'.symm ▸ (W i : f y ∈ N i)), c i (W i)]; exact T i x e' y rfl
  have o : dist x y < ε := lt_of_not_ge (fun k => rF ⟨x, y, e', rfl, k⟩)
  by_cases u : ∃ i, f y ∈ N i
  · obtain ⟨i, u⟩ := u; rw [c i (show f x ∈ N i from e'.symm ▸ u), c i u]
    have k : f y ∈ ({i.val}ᶜ : Set Y) := fun t => rF ((mem_singleton_iff.mp t).symm ▸ i.prop)
    rcases r i _ (mem_image_of_mem _ k) with m|m
    · exact m x e' y rfl
    rw [m (show x ∈ f ⁻¹' {f y} from e'), m (show y ∈ f ⁻¹' {f y} from rfl)]; exact o
  have t (v) (b : f v = f y) : v ∉ ⋃ z, f ⁻¹' N z := fun w => by
    obtain ⟨v', a⟩ := mem_iUnion.mp w; exact u ⟨v', b ▸ (show f v ∈ N v' from a)⟩
  rw [S (t _ e'), S (t _ rfl)]; exact o

end
end GeometricTopology.Shrinking

end

end OAI
