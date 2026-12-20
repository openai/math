module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Pair
public section

/-- Some of our computations focus on an ordered pair of edges. -/
@[ext] structure Focus (ι : Type*) where
  i : ι
  j : ι
  ne : i ≠ j

namespace Focus
open Classical Finset
variable {ι κ α β : Type*} (f : Focus ι)

@[expose] def map (g : ι → κ) (h : g f.i ≠ g f.j) : Focus κ :=
  ⟨g f.i, g f.j, h⟩

def pair : Finset ι := {f.i, f.j}

lemma mem_pair {k : ι} : k ∈ f.pair ↔ k = f.i ∨ k = f.j := by simp [pair]

@[simp] lemma i_mem_pair : f.i ∈ f.pair := f.mem_pair.mpr (.inl rfl)
@[simp] lemma j_mem_pair : f.j ∈ f.pair := f.mem_pair.mpr (.inr rfl)

lemma pair_eq [DecidableEq ι] : f.pair = {f.i, f.j} := by ext; simp [mem_pair]

@[simp] lemma card_pair : f.pair.card = 2 := by simp [pair, f.ne]

@[to_additive] lemma prod_pair [CommMonoid α] (a : ι → α) :
    ∏ k ∈ f.pair, a k = a f.i * a f.j := by simp [pair, f.ne]

def edit (a : ι → α) (x y : α) (k : ι) : α :=
  if k = f.i then x else if k = f.j then y else a k

variable {a b : ι → α} {x y : α}

@[simp] lemma edit_i : f.edit a x y f.i = x := by simp [edit]

@[simp] lemma edit_j : f.edit a x y f.j = y := by simp [edit, f.ne.symm]

lemma edit_off {k : ι} (h : k ∉ f.pair) : f.edit a x y k = a k := by
  rw [mem_pair, not_or] at h
  simp [edit, h]

/-- Elimination splitting into focused and other coordinates. -/
@[elab_as_elim] lemma cases {p : ι → Prop} (k : ι)
    (first : p f.i) (second : p f.j) (other : ∀ i, i ∉ f.pair → p i) :
    p k := by
  by_cases h : k ∈ f.pair
  · rcases f.mem_pair.mp h with rfl|rfl <;> assumption
  · exact other k h

@[simp] lemma edit_self (a : ι → α) : f.edit a (a f.i) (a f.j) = a := by
  funext k
  refine f.cases k ?_ ?_ ?_
  · exact f.edit_i
  · exact f.edit_j
  · exact fun _ h => f.edit_off h

@[simp] lemma edit_edit (u v : α) : f.edit (f.edit a x y) u v = f.edit a u v := by
  funext k
  unfold edit
  split_ifs <;> rfl

lemma map_edit (g : α → β) :
    (fun k => g (f.edit a x y k)) = f.edit (fun k => g (a k)) (g x) (g y) := by
  funext k
  unfold edit
  split_ifs <;> rfl

lemma edit_le_edit [Preorder α] {x' y' : α}
    (hx : x ≤ x') (hy : y ≤ y') :
    f.edit a x y ≤ f.edit a x' y' := by
  intro k
  unfold edit
  split_ifs
  · exact hx
  · exact hy
  · exact le_rfl

variable [Fintype ι]

def rest : Finset ι := univ \ f.pair

lemma mem_rest {k : ι} : k ∈ f.rest ↔ k ∉ f.pair := by simp [rest]

lemma rest_eq [DecidableEq ι] : f.rest = univ \ f.pair := by ext; simp [mem_rest]

lemma edit_rest {k : ι} (h : k ∈ f.rest) : f.edit a x y k = a k :=
  f.edit_off (f.mem_rest.mp h)

lemma pair_union_rest [DecidableEq ι] : f.pair ∪ f.rest = univ := by
  ext k
  simp [mem_rest, Classical.em]

lemma disjoint : Disjoint f.pair f.rest :=
  disjoint_right.mpr fun _ h => f.mem_rest.mp h

lemma card_eq : Fintype.card ι = 2 + f.rest.card := by
  rw [← card_univ, ← f.pair_union_rest, card_union_of_disjoint f.disjoint, card_pair]

@[to_additive] lemma prod_split [CommMonoid α] (a : ι → α) :
    ∏ k, a k = a f.i * a f.j * ∏ k ∈ f.rest, a k := by
  rw [← f.pair_union_rest, prod_union f.disjoint, prod_pair]

@[to_additive] lemma prod_edit [CommMonoid α] (a : ι → α) (x y : α) :
    ∏ k, f.edit a x y k = x * y * ∏ k ∈ f.rest, a k := by
  rw [f.prod_split, edit_i, edit_j]
  exact congrArg _ (prod_congr rfl fun _ h => f.edit_rest h)

end Focus
end
end OAI.NumberTheory.BSD.C06.Pair
