module

public import OAI.NumberTheory.Langlands.AG.BivCore
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.BigOperators

/-!
# Split gradings

Lightweight rational split gradings. We define projectors unconditionally;
a splitting hypothesis ensures they act as expected and that homogeneous
elements span.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {M N : Type*}
variable [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- A split grading (there needn't globally be a finite bound on degrees). -/
structure SplitGrading (G : ℤ → Submodule ℚ M) : Prop where
  span : Submodule.span ℚ {x | ∃ i, x ∈ G i} = ⊤
  exists_proj (i : ℤ) : ∃ f : M →ₗ[ℚ] M,
    ∀ ⦃j : ℤ⦄ ⦃x⦄, x ∈ G j → f x = if i = j then x else 0

/-- Projector to graded part, specified for split gradings. -/
def gradeProj (G : ℤ → Submodule ℚ M) (i : ℤ) : M →ₗ[ℚ] M :=
  Classical.epsilon fun f => ∀ ⦃j : ℤ⦄ ⦃x⦄, x ∈ G j → f x = if i = j then x else 0

namespace SplitGrading

variable {G : ℤ → Submodule ℚ M} {H : ℤ → Submodule ℚ N} {x : M} {i j : ℤ}

lemma proj_eq (h : SplitGrading G) (i : ℤ) (hx : x ∈ G j) :
    gradeProj G i x = if i = j then x else 0 :=
  Classical.epsilon_spec (h.exists_proj i) hx

lemma proj_self (h : SplitGrading G) (hx : x ∈ G i) : gradeProj G i x = x :=
  (h.proj_eq i hx).trans (ite_eq_left rfl)

lemma proj_zero (h : SplitGrading G) (hne : i ≠ j) (hx : x ∈ G j) : gradeProj G i x = 0 :=
  (h.proj_eq i hx).trans (ite_eq_right hne)

@[elab_as_elim]
lemma inductionOn (h : SplitGrading G) {P : M → Prop} (x : M)
    (homog : ∀ i x, x ∈ G i → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  -- strengthen to all scalar multiples
  suffices ∀ a : ℚ, P (a • x) by simpa using this 1
  have hm : x ∈ Submodule.span ℚ {x | ∃ i, x ∈ G i} := by rw [h.span]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hx⟩ := hx
    exact fun a => homog i _ ((G i).smul_mem a hx)
  | zero => intro a; rw [smul_zero]; exact homog 0 _ (G 0).zero_mem
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add]
    exact add _ _ (hx a) (hy a)
  | smul b x _ hx => intro a; rw [← mul_smul]; exact hx _

lemma proj_mem (h : SplitGrading G) (i : ℤ) (x : M) : gradeProj G i x ∈ G i := by
  induction x using h.inductionOn with
  | homog j x hx =>
    rw [h.proj_eq i hx]
    split
    · subst j; exact hx
    · exact (G i).zero_mem
  | add x y hx hy => rw [map_add]; exact (G i).add_mem hx hy

lemma finite_sum (h : SplitGrading G) (x : M) :
    ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ i ∈ t, gradeProj G i x = x := by
  induction x using h.inductionOn with
  | homog i x hx =>
    refine ⟨{i}, fun t ht => ?_⟩
    have : i ∈ t := ht (Finset.mem_singleton_self i)
    simp [fun j => h.proj_eq j hx, this]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun u hu => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs u (Finset.subset_union_left.trans hu), ht u (Finset.subset_union_right.trans hu)]

lemma sum_proj (h : SplitGrading G) {s : Finset ℤ}
    (hx : ∀ i ∉ s, gradeProj G i x = 0) :
    ∑ i ∈ s, gradeProj G i x = x := by
  obtain ⟨t, ht⟩ := h.finite_sum x
  exact (Finset.sum_subset Finset.subset_union_left (fun i _ => hx i)).trans
    (ht (s ∪ t) Finset.subset_union_right)

lemma ext (h : SplitGrading G) {y : M}
    (e : ∀ i, gradeProj G i x = gradeProj G i y) : x = y := by
  have := h.sum_proj (x := x-y) (s := ∅) (fun i _ => by rw [map_sub, e, sub_self])
  rw [Finset.sum_empty] at this
  exact sub_eq_zero.mp this.symm

lemma mem_iff (h : SplitGrading G) :
    x ∈ G i ↔ ∀ j, j ≠ i → gradeProj G j x = 0 := by
  refine ⟨fun hx j hji => h.proj_zero hji hx, fun hx => ?_⟩
  rw [← h.sum_proj (s := {i}) (fun j hj => hx j (by simpa using hj)), Finset.sum_singleton]
  exact h.proj_mem i x

lemma map_proj' (h : SplitGrading G) (h' : SplitGrading H) (f : M →ₗ[ℚ] N)
    (d : ℤ → ℤ) (hd : Function.Injective d)
    (hf : ∀ ⦃i x⦄, x ∈ G i → f x ∈ H (d i)) (i : ℤ) (x : M) :
    f (gradeProj G i x) = gradeProj H (d i) (f x) := by
  induction x using h.inductionOn with
  | homog j x hx =>
    rw [h.proj_eq i hx, h'.proj_eq _ (hf hx)]
    simp only [hd.eq_iff]
    split
    · rfl
    · exact map_zero _
  | add x y hx hy => simp only [map_add, hx, hy]

lemma map_proj (h : SplitGrading G) (h' : SplitGrading H) (f : M →ₗ[ℚ] N)
    (hf : ∀ ⦃i x⦄, x ∈ G i → f x ∈ H i) (i : ℤ) (x : M) :
    f (gradeProj G i x) = gradeProj H i (f x) :=
  h.map_proj' h' f id Function.injective_id hf i x

end SplitGrading

end OAI.NumberTheory.Langlands.AG
