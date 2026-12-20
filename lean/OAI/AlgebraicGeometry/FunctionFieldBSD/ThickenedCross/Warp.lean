module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Inflate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Margin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Graph data on jets

Covers both opposite-sign pair diagonals and the full Frobenius graph
via an index set J of active slots, some twisted by Frobenius.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

open Jet

/-- Which active slots twist. Need at least one untwisted pivot. -/
structure Warp (J : Type) (q : ℕ) where
  twist : J → Bool
  pos : 0 < q
  pivot : ∃ j, twist j = false

namespace Warp

variable {k S J ι : Type} [Field k] {n q w : ℕ} (G : Warp J q)

/-- Expansion weight of one slot. -/
def scale (j : J) : ℤ := if G.twist j then q else 1

lemma scale_ge (j : J) : 1 ≤ G.scale j := by
  unfold scale
  split
  · have := G.pos
    omega
  · exact le_rfl

lemma scale_nonneg (j : J) : 0 ≤ G.scale j :=
  zero_le_one.trans (G.scale_ge j)

/-- Per-slot action. -/
def act (j : J) : Jet k S n →ₐ[k] Jet k S n :=
  letI : NeZero q := ⟨G.pos.ne'⟩
  if G.twist j then inflate q (Nat.le_mul_of_pos_left _ G.pos) else .id k _

def bandAct (j : J) : Band k S n w →ₐ[k] Band k S n w :=
  letI : NeZero q := ⟨G.pos.ne'⟩
  if G.twist j then
    bandInflate q (Nat.le_mul_of_pos_left _ G.pos) (Nat.le_mul_of_pos_left _ G.pos)
  else .id k _

lemma bandAct_paint (w : ℕ) (j : J) (z : Jet k S n) :
    G.bandAct j (paint w z) = paint w (G.act j z) := by
  let : NeZero q := ⟨G.pos.ne'⟩
  cases h : G.twist j <;> simp [bandAct, act, h, bandInflate_paint]

lemma bound_act (j : J) {D : Dir} {m : ℤ} {z : Jet k S n} (h : z.Bound D m) :
    (G.act j z).Bound D (G.scale j * m) := by
  let : NeZero q := ⟨G.pos.ne'⟩
  cases hj : G.twist j
  · simpa [act, scale, hj]
  · simpa [act, scale, hj] using h.inflate q (Nat.le_mul_of_pos_left _ G.pos)

lemma act_t (j : J) (m : ℤ) : G.act j (t m : Jet k S n) = t (G.scale j * m) := by
  let : NeZero q := ⟨G.pos.ne'⟩
  cases h : G.twist j <;> simp [act, scale, h]

variable [Fintype J]

/-- Total weight. -/
def weight : ℤ := ∑ j, G.scale j

lemma weight_nonneg : 0 ≤ G.weight :=
  Finset.sum_nonneg fun j _ => G.scale_nonneg j

/-- Graph margin. -/
def merge (m : ι → ℤ) (a : J → ι) : ℤ :=
  ∑ j, G.scale j * m (a j)

/-- Graph tensor coordinates. -/
def graph (z : J → ι → Jet k S n) (a : J → ι) : Jet k S n :=
  ∏ j, G.act j (z j (a j))

def bandGraph (z : J → ι → Band k S n w) (a : J → ι) : Band k S n w :=
  ∏ j, G.bandAct j (z j (a j))

variable {m : ι → ℤ} {z : J → ι → Jet k S n}

lemma merge_lo {c : ℤ} (h : ∀ i, c ≤ m i) (a : J → ι) :
    G.weight * c ≤ G.merge m a := by
  rw [weight, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (G.scale_nonneg j)

lemma merge_hi {c : ℤ} (h : ∀ i, m i ≤ c) (a : J → ι) :
    G.merge m a ≤ G.weight * c := by
  rw [weight, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (G.scale_nonneg j)

lemma bound_graph {D : Dir} {b : ℤ} (hz : ∀ j i, (z j i).Bound D b) (a : J → ι) :
    (G.graph z a).Bound D (G.weight * b) := by
  rw [weight, Finset.sum_mul]
  exact Bound.prod fun j _ => G.bound_act j (hz j (a j))

lemma graph_vertical (hz : ∀ j, z j ∈ vertical) :
    G.graph z ∈ vertical := by
  intro a
  simpa using G.bound_graph hz a

lemma graph_inside (hz : ∀ j, z j ∈ inside m) :
    G.graph z ∈ inside (G.merge m) := by
  intro a
  rw [merge, ← Finset.sum_neg_distrib]
  exact Bound.prod fun j _ => by
    rw [← mul_neg]
    exact G.bound_act j (hz j (a j))

lemma t_sum (f : J → ℤ) :
    (t (∑ j, f j) : Jet k S n) = ∏ j, t (f j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, ← t_mul, ih]

lemma paint_prod (w : ℕ) (f : J → Jet k S n) (h : ∀ j, (f j).Hor 0) :
    paint w (∏ j, f j) = ∏ j, paint w (f j) := by
  let f' : J → H k S n := fun j => ⟨_, h j⟩
  rw [show ∏ j, f j = (H k S n).val (∏ j, f' j) by rw [map_prod]; rfl]
  exact map_prod (paintH w) f' _

lemma tip_graph (w : ℕ) (hz : ∀ j, z j ∈ inside m) :
    tip (G.merge m) w (G.graph z) = G.bandGraph (fun j => tip m w (z j)) := by
  funext a
  rw [tip_apply, merge, t_sum, graph, ← Finset.prod_mul_distrib]
  simp only [← G.act_t, ← map_mul]
  rw [paint_prod]
  · simp only [bandGraph, tip_apply, bandAct_paint]
  · intro j
    simpa using G.bound_act j (inside_iff.mp (hz j) (a j))

end Warp
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
