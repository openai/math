module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Basic.Real.Basic

/-!
Finite pools of admissible places of sufficient weight.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Finset Filter


variable {ι J : Type*}

def Pool (w : ι → ℝ) (m : ℝ) (p : ι → Prop) : Prop :=
  ∃ s : Finset ι, (∀ i ∈ s, p i) ∧ m ≤ ∑ i ∈ s, w i

namespace Pool

variable {w : ι → ℝ} {p q : ι → Prop} {m n : ℝ}

lemma weaken (h : Pool w m p) (hle : n ≤ m) : Pool w n p := by
  obtain ⟨s,g,r⟩ := h
  exact ⟨s,g,hle.trans r⟩

lemma imp (h : Pool w m p) (hq : ∀ i, p i → q i) : Pool w m q := by
  obtain ⟨s,g,r⟩ := h
  exact ⟨s,fun i hi => hq i (g i hi),r⟩

lemma sum (t : Finset J) (a : J → ℝ) (good : J → ι → Prop)
    (uniq : ∀ j ∈ t, ∀ k ∈ t, ∀ i, good j i → good k i → j = k)
    (h : ∀ j ∈ t, Pool w (a j) (good j)) :
    Pool w (∑ j ∈ t, a j) (fun i => ∃ j ∈ t, good j i) := by
  classical
  choose! s g r using h
  refine ⟨t.biUnion s, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
    exact ⟨j,hj,g j hj i hi⟩
  · rw [sum_biUnion]
    · exact sum_le_sum r
    · intro j hj k hk hne
      exact disjoint_left.mpr fun i h1 h2 =>
        hne (uniq j hj k hk i (g _ hj i h1) (g _ hk i h2))

end Pool

lemma avoid (rate : ι → ℝ) (p : ι → Prop) (hp : ∀ᶠ i in cofinite, p i)
    (a : ℝ) :
    ∀ᶠ x in atTop, ∀ i, x + a < rate i → p i := by
  have h : Set.Finite {i | ¬ p i} := hp
  obtain ⟨b,hb⟩ := (h.image rate).bddAbove
  filter_upwards [eventually_ge_atTop (b-a)] with x hx i hi
  by_contra hn
  exact (lt_of_le_of_lt (sub_le_iff_le_add.mp hx) hi).not_ge (hb ⟨i,hn,rfl⟩)

end OAI.NumberTheory.BSD.C04.G.Move
