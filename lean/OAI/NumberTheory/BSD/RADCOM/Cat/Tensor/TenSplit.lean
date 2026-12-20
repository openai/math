module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

/-!
# Splitting products with commuting factors

Helpers for `Finset.ten`, especially tensor products of apart families.
Rewrite products on a whole finite index type by products on embedded
types, including versions peeling off one index.
-/

public section
namespace Finset
open scoped Function Classical

variable {ι κ ν A : Type*} [Monoid A] {g : ι → A}

lemma ten_map_embedding (e : κ ↪ ι) (s : Finset κ)
    (h : Pairwise (Commute on g)) {f : κ → A} (he : ∀ k ∈ s, g (e k) = f k) :
    (s.map e).ten g = s.ten f := by
  refine Eq.symm (ten_bijOn (e := e) ?_ (fun k hk => (he k hk).symm) ?_)
  · rw [coe_map]
    exact ⟨Set.mapsTo_image .., e.injective.injOn, fun _ hv => hv⟩
  · intro k hk l hl hd
    change Commute (f k) (f l)
    rw [← he k hk, ← he l hl]
    exact h (e.injective.ne hd)

lemma ten_peel {s : Finset ι} (i : ι) (hi : i ∈ s)
    (h : Pairwise (Commute on g)) [DecidableEq ι] :
    s.ten g = g i * (s.filter (· ≠ i)).ten g := by
  let rest := s.filter (· ≠ i)
  have hn : i ∉ rest := by simp [rest]
  have he : s = insert i rest := by
    ext j
    by_cases hj : j = i <;> simp [hj, rest, hi]
  exact (ten_congr he (fun _ _ => rfl)).trans (ten_insert hn (fun _ _ _ _ hd => h hd))

variable [Fintype ι] [Fintype κ] {e : κ ↪ ι} {f : κ → A}

lemma ten_univ_pull (e : κ ↪ ι) (hs : Function.Surjective e)
    (h : Pairwise (Commute on g)) (he : ∀ k, g (e k) = f k) :
    univ.ten g = univ.ten f := by
  have hu : univ.map e = univ :=
    eq_univ_of_forall (fun i => mem_map.mpr <| by
      obtain ⟨k, rfl⟩ := hs i
      exact ⟨k, mem_univ _, rfl⟩)
  rw [← hu]
  exact ten_map_embedding e univ h (fun k _ => he k)

lemma ten_univ_emb (e : κ ↪ ι) (h : Pairwise (Commute on g))
    (he : ∀ k, g (e k) = f k) :
    univ.ten g = univ.ten f * (univ.filter (· ∉ Set.range e)).ten g := by
  let rest := univ.filter (· ∉ Set.range e)
  have hd : Disjoint (univ.map e) rest := by
    rw [disjoint_left]
    intro i hi hir
    obtain ⟨k,-,heq⟩ := mem_map.mp hi
    exact (mem_filter.mp hir).2 ⟨k,heq⟩
  have hu : univ = univ.map e ∪ rest := by
    ext i
    simp only [rest, mem_union, mem_map, mem_filter, mem_univ, true_and, true_iff]
    exact em (i ∈ Set.range e)
  refine (ten_congr hu (fun _ _ => rfl)).trans ?_
  rw [ten_union hd (fun _ _ _ _ hd => h hd), ten_map_embedding _ _ h (fun k _ => he k)]

lemma ten_univ_split [Fintype ν] (e : κ ↪ ι) (e' : ν ↪ ι)
    (hd : ∀ k n, e k ≠ e' n)
    (hc : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range e')
    (h : Pairwise (Commute on g))
    {f' : ν → A}
    (he : ∀ k, g (e k) = f k) (he' : ∀ n, g (e' n) = f' n) :
    univ.ten g = univ.ten f * univ.ten f' := by
  have eq : univ.filter (· ∉ Set.range e) = univ.map e' := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi; exact (hc i).resolve_left hi
    · rintro ⟨n,rfl⟩ ⟨k,heq⟩
      exact hd k n heq
  rw [ten_univ_emb e h he, eq, ten_map_embedding _ _ h (fun n _ => he' n)]

lemma ten_univ_peel_emb (i : ι) (e : κ ↪ ι)
    (hr : ∀ j, j ∈ Set.range e ↔ j ≠ i)
    (h : Pairwise (Commute on g)) (he : ∀ k, g (e k) = f k) :
    univ.ten g = g i * univ.ten f := by
  have eq : univ.filter (· ≠ i) = univ.map e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact (hr j).symm
  rw [ten_peel i (mem_univ i) h, eq, ten_map_embedding _ _ h (fun k _ => he k)]

end Finset
