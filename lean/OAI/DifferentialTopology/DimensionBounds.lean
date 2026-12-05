module

public import OAI.DifferentialTopology.TriplePoints

/-! Dimension bounds for sets covered by countably many parametrized images. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {W X Y Z : Type}
 [TopologicalSpace W] [SmoothRetract W] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]

/-- Entire map, only used at smooth points. -/
structure ParametrizedMap (Y : Type) where
 source : Type
 [topology : TopologicalSpace source]
 [smoothRetract : SmoothRetract source]
 map : source → Y

attribute [instance] ParametrizedMap.topology ParametrizedMap.smoothRetract
omit [TopologicalSpace Y][SmoothRetract Y] in
def parametrizeMap (f : X → Y) : ParametrizedMap Y where
 source := X
 map := f

def HasParametrizedCover (n : ℕ) (K : Set Y) (A : Set (ParametrizedMap Y)) : Prop :=
 ∀ y ∈ K, ∃ a ∈ A,∃ u : a.source, SmoothAt a.map u ∧ localDim u ≤ n ∧ a.map u = y

def CountablyParametrized (n : ℕ) (K : Set Y) : Prop :=∃ A : Set
    (ParametrizedMap Y), A.Countable ∧ HasParametrizedCover n K A

variable {n m : ℕ} {K L : Set Y}
lemma HasParametrizedCover.mono {A B : Set (ParametrizedMap Y)} (a : HasParametrizedCover n K A)
    (b : A ⊆ B) : HasParametrizedCover n K B := by
 intro y m; obtain ⟨q, h, t⟩ := a _ m; exact ⟨q, b h, t⟩

lemma CountablyParametrized.mono (a : CountablyParametrized n K) (h : n ≤ m) :
    CountablyParametrized m K := by
 obtain ⟨A, b, c⟩ := a; refine ⟨A, b,?_⟩
 intro y d; obtain ⟨q, i, u, g, r, t⟩ := c _ d; exact ⟨q, i, u, g, r.trans h, t⟩

lemma CountablyParametrized.subset (a : CountablyParametrized n K) (i : L ⊆ K) :
    CountablyParametrized n L := by
 obtain ⟨A, b, c⟩ := a; exact ⟨A, b, fun y d => c y (i d)⟩

lemma CountablyParametrized.empty : CountablyParametrized n (∅: Set Y) :=
    ⟨∅, countable_empty, fun _ m => m.elim⟩

lemma CountablyParametrized.union (a : CountablyParametrized n K)
    (b : CountablyParametrized n L) : CountablyParametrized n (K ∪ L) := by
 obtain ⟨A, d, i⟩ := a; obtain ⟨B, h, j⟩ := b
 exact ⟨_, d.union h, fun y m => m.elim (i.mono subset_union_left y) (j.mono subset_union_right y)⟩

lemma countablyParametrized_source {R : Set X} (f : X → Y) (a :∀ x ∈ R, SmoothAt f x)
    (b :∀ x ∈ R, localDim x ≤ n) : CountablyParametrized n (f '' R) :=
 ⟨_, countable_singleton (parametrizeMap f), by rintro _ ⟨x, m, rfl⟩; exact ⟨_, rfl, x, a _ m, b _ m, rfl⟩⟩

lemma CountablyParametrized.image (i : CountablyParametrized n K) (f : Y → Z)
    (a :∀ x ∈ K, SmoothAt f x) : CountablyParametrized n (f '' K) := by
 obtain ⟨A, b, d⟩ := i
 refine ⟨_, b.image (fun t => parametrizeMap (f ∘ t.map)),?_⟩
 rintro _ ⟨x, m, rfl⟩
 obtain ⟨q, c, y, s, t, rfl⟩ := d x m
 exact ⟨_, ⟨q, c, rfl⟩, y, s.thenComp (a _ m), t, rfl⟩

lemma _root_.OAI.DifferentialTopology.countablyParametrized (a : K.Countable) : CountablyParametrized n K := by
 refine ⟨_, a.image (fun y => parametrizeMap (fun _ : Fin 0 → ℝ => y)),?_⟩
 intro y m; refine ⟨_, ⟨y, m, rfl⟩, (0 : Fin 0 → ℝ), SmoothAt.const ..,?_, rfl⟩
 show localDim (0 : Fin 0 → ℝ) ≤ _
 rw[localDim_eq_finrank, finrank_zero_iff.2 (by infer_instance)]; exact Nat.zero_le _

lemma countablyParametrized_biUnion {α : Type*} {A : Set α} {K : α → Set Y}
    (a : A.Countable) (h :∀ i ∈ A, CountablyParametrized n (K i)) : CountablyParametrized n (⋃i ∈ A, K i) := by
 choose U b c using h
 refine ⟨_, a.biUnion b,?_⟩
 intro y v
 obtain ⟨i, d, m⟩ := mem_iUnion₂.1 v
 obtain ⟨q, w, t⟩ := c i d y m
 exact ⟨q, mem_iUnion₂.2 ⟨i, d, w⟩, t⟩

lemma countablyParametrized_iUnion {α : Type*}[Countable α] {K : α → Set Y}
    (h :∀ i, CountablyParametrized n (K i)) : CountablyParametrized n (⋃i, K i) := by
 simpa using countablyParametrized_biUnion (K := K) countable_univ (fun i _ => h i)

lemma CountablyParametrized.prod {L : Set Z} (a : CountablyParametrized n K)
    (b : CountablyParametrized m L) : CountablyParametrized (n+m) (K ×ˢ L) := by
 obtain ⟨A, i, u⟩ := a; obtain ⟨B, j, v⟩ := b
 refine ⟨_, (i.prod j).image (fun p => parametrizeMap (Prod.map p.1.map p.2.map)),?_⟩
 rintro ⟨y, z⟩ ⟨k, l⟩
 obtain ⟨p, c, x, s, d, e⟩ := u _ k
 obtain ⟨q, b, w, t, h, g⟩ := v _ l
 exact ⟨_, ⟨(p, q), ⟨c, b⟩, rfl⟩, (x, w), s.split t, (localDim_split _).trans_le (add_le_add d h), Prod.ext e g⟩

lemma local_countablyParametrized (a :∀ x ∈ K,∃ s ∈ 𝓝[K] x, CountablyParametrized n s) :
    CountablyParametrized n K := by
 classical
 choose U h w using fun x =>
    show ∃ U, CountablyParametrized n U ∧ (x ∈ K → U ∈ 𝓝[K] x) by
       by_cases m : x ∈ K
       · obtain ⟨s, v, e⟩ := a x m; exact ⟨s, e, fun _ => v⟩
       exact ⟨∅,.empty, by simp[m]⟩
 obtain ⟨T, _, b, d⟩ := countable_cover_nhdsWithin w
 exact (countablyParametrized_biUnion b (fun x _ => h x)).subset d

end DifferentialTopology

end

end

end OAI

namespace Set.Countable

export OAI.DifferentialTopology (countablyParametrized)

end Set.Countable
