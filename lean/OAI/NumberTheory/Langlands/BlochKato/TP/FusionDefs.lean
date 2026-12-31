module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Fusing conventions on pairs of axis decrements

Say a rectangle has a property H(x,y) of decrements on two axes.
This might mean a given subspace passes a triangular split constraint:
`Z ≤ W(−x) ⊔ W(−y)`. If a predicate in x (for fixed y)
is stable under replacing disjoint x,x' by their sum, we can check
it on a finite partition. This file packages such closure properties,
including passage from sub-decrements missing arbitrarily little width.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {P : Type*} [AddCommGroup P] [Lattice P]

/-- Fuse in one variable. -/
structure Fuses (J : P → Prop) : Prop where
  zero : J 0
  mono {x y} : 0 ≤ x → x ≤ y → J y → J x
  add {x y} : x ⊓ y = 0 → J x → J y → J (x+y)

/-- Closed, fusing predicate on two variables. Only values at nonnegative arguments matter. -/
structure PairFusion (w : P → ℝ) (H : P → P → Prop) : Prop where
  left {y} : 0 ≤ y → Fuses (H · y)
  right {x} : 0 ≤ x → Fuses (H x ·)
  limit {x y} : (∀ ε : ℝ, 0 < ε →
    ∃ a b, 0 ≤ a ∧ a ≤ x ∧ 0 ≤ b ∧ b ≤ y ∧
      w x < w a + ε ∧ w y < w b + ε ∧ H a b) → H x y

variable [IsOrderedAddMonoid P] {w : P → ℝ} {H : P → P → Prop}


theorem Fuses.inf_add_zero {x y c : P} (hx : c ⊓ x = 0) (hy : c ⊓ y = 0) :
    c ⊓ (x+y) = 0 := by
  have x0 := hx.ge.trans inf_le_right
  have y0 := hy.ge.trans inf_le_right
  apply le_antisymm _ (le_inf (hx.ge.trans inf_le_left) (add_nonneg x0 y0))
  rw [← hx]
  apply le_inf inf_le_left
  calc
    _ ≤ (x+c) ⊓ (x+y) := inf_le_inf_right _ (le_add_of_nonneg_left x0)
    _ = x := by rw [← add_inf, hy, add_zero]

theorem Fuses.inf_sum_zero {ι : Type*} {f : ι → P} {s : Finset ι} {c : P}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, c ⊓ f i = 0) :
    c ⊓ (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, inf_of_le_right hc]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact Fuses.inf_add_zero (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Fuses.sum {ι : Type*} {f : ι → P} {J : P → Prop}
    (h : Fuses J) (hf : ∀ i, 0 ≤ f i)
    (hp : Pairwise fun i j => f i ⊓ f j = 0) (hJ : ∀ i, J (f i)) (s : Finset ι) :
    J (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply h.add _ (hJ i) ih
    exact Fuses.inf_sum_zero (hf i) fun j hj => hp (by rintro rfl; exact hi hj)

/-- Approximation by two finite partitions into disjoint pieces. -/
theorem PairFusion.of_approx (h : PairFusion w H) {x y : P}
    (hxy : ∀ ε : ℝ, 0 < ε →
      ∃ (m n : ℕ) (a : Fin m → P) (b : Fin n → P),
      (∀ i, 0 ≤ a i) ∧ Pairwise (fun i i' => a i ⊓ a i' = 0) ∧
      (∑ i, a i) ≤ x ∧ w x < w (∑ i, a i) + ε ∧
      (∀ j, 0 ≤ b j) ∧ Pairwise (fun j j' => b j ⊓ b j' = 0) ∧
      (∑ j, b j) ≤ y ∧ w y < w (∑ j, b j) + ε ∧
      ∀ i j, H (a i) (b j)) :
    H x y := by
  apply h.limit
  intro ε hε
  obtain ⟨m,n,a,b,a0,ap,ax,aw,b0,bp,bx,bw,hab⟩ := hxy ε hε
  have hb := Finset.sum_nonneg (s := Finset.univ) fun j _ => b0 j
  exact ⟨_, _, Finset.sum_nonneg fun i _ => a0 i, ax, hb, bx, aw, bw,
    (h.left hb).sum a0 ap (fun i => (h.right (a0 i)).sum b0 bp (hab i) _) _⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
