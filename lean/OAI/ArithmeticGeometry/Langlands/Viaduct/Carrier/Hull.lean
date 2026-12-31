module

import Mathlib.Algebra.BigOperators.Ring.Finset

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Crate

/-!
# Packing a family of independent slots
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


variable {ι : Type} [Fintype ι]

def joint (x : ι → V.Cut) : V.Cut := Finset.univ.inf x
lemma joint_le (x : ι → V.Cut) (i : ι) : joint x ≤ x i := Finset.inf_le (Finset.mem_univ i)

lemma Paid.joint {x : ι → V.Cut} (h : ∀ i, Paid (x i)) : Paid (joint x) := by
  classical
  unfold Carrier.joint
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => exact .top _
  | @insert i s _ ih => rw [Finset.inf_insert]; exact (h i).inf ih

lemma fee_joint (hv : V.Neutral) {x : ι → V.Cut} (h : ∀ i, Paid (x i)) :
    fee (joint x) ≤ ∑ i, fee (x i) := by
  classical
  unfold joint
  suffices ∀ t : Finset ι, Paid (t.inf x) ∧ fee (t.inf x) ≤ ∑ i ∈ t, fee (x i) from (this _).2
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Paid.top, fee_clear (clear_top hv)]
  | @insert i t hit ih =>
    rw [Finset.inf_insert, Finset.sum_insert hit]
    exact ⟨(h i).inf ih.1, ((h i).fee_inf ih.1 hv).trans (add_le_add le_rfl ih.2)⟩

def hull (y : ι → V.Cut) (r : ι → T.Cut) := joint fun i => crate (y i) (r i)

lemma shallow (x : V.Cut) : slack x ≤ V.rank := sub_le_self _ (R.rank_nonneg _)

structure Bays (s : T.Cut) (r : ι → T.Cut) : Prop where
  paid (i) : Paid (r i)
  fresh : s ⊔ joint r = ⊤
  free : slack (joint r) = ∑ i, slack (r i)

variable {s : T.Cut} {r : ι → T.Cut} (h : Bays s r) (y : ι → V.Cut)

lemma hull_le (r : ι → T.Cut) (i : ι) :
    hull y r ≤ crate (y i) (r i) := joint_le _ i

lemma hull_deck (r : ι → T.Cut) : north V (joint r) ≤ hull y r :=
  Finset.le_inf (fun i _ => le_trans (north_mono V (joint_le r i)) le_sup_right)

include h

lemma Bays.deck (c : V.Cut) :
    tile c s ⊔ hull y r = east T c ⊔ hull y r := by
  refine le_antisymm (sup_le_sup ?_ le_rfl) (sup_le ?_ le_sup_right)
  · rw [tile_inf]
    exact inf_le_left
  rw [← tile_east, ← h.fresh, tile, Sb.tensor_sup]
  exact sup_le_sup le_rfl ((show tile c (joint r) ≤ north V (joint r) by
    rw [tile_inf]; exact inf_le_right).trans (hull_deck y r))

lemma Bays.full : north V s ⊔ hull y r = ⊤ := by
  rw [← tile_north, h.deck, east_top, top_sup_eq]

lemma Bays.large (c : V.Cut) :
    rk (east T c ⊓ hull y r) =
      rk c * rk (joint r) + ∑ i, rk (c ⊓ y i) * slack (r i) :=
  Sb.cells_rank Finset.univ y r c h.free.symm

lemma Bays.clearance (c : V.Cut) :
    slack (tile c s ⊔ hull y r) = ∑ i, slack (c ⊔ y i) * slack (r i) := by
  have b := h.large y ⊤
  simp only [east_top, top_inf_eq, rank_top] at b
  have a := rk_sup_add_rk_inf (east T c) (hull y r)
  rw [h.large, east_rank, b] at a
  have u i : slack (c ⊔ y i) = (V.rank - rk c) - rk (y i) + rk (c ⊓ y i) := by
    rw [slack]
    linarith [rk_sup_add_rk_inf c (y i)]
  rw [h.deck, slack, width]
  simp only [u, add_mul]
  conv_rhs =>
    rw [Finset.sum_add_distrib]
    lhs
    arg 2
    ext i
    rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h.free, slack]
  linarith

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
