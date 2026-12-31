module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Locker

/-!
# Profit after amplification
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac Topology

variable {R : Arith} {V T : R.Bundle}


namespace Manifest

open NumberTheory.Langlands

variable [R.Coherent] {S : Scalar R}

lemma profit_sup (F : Manifest V) {y z : V.Cut} (h : y ⊓ z = ⊥) :
    F.profit y + F.profit z ≤ F.profit (y ⊔ z) := by
  have dis {a b : V.Cut} (d : a ⊓ b = ⊥) : rk (a ⊔ b) = rk a + rk b := by
    rw [← rk_sup_add_rk_inf,d,rk_bot,add_zero]
  rw [profit,profit,profit,dis h,mul_add,sub_add_sub_comm, ← Finset.sum_add_distrib]
  apply sub_le_sub_right
  refine Finset.sum_le_sum fun i _ => ?_
  have d : (F.x i ⊓ y) ⊓ (F.x i ⊓ z) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans_eq h)
  rw [← dis d]
  exact rk_mono (sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right))

omit [R.Coherent] in
lemma profit_tile (F : Manifest V) (y : V.Cut) (s : T.Cut) :
    (F.lift T).profit (tile y s) = F.profit y * rk s := by
  unfold profit lift
  rw [tile_rank, sub_mul, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← tile_rank, tile_inf, tile_inf, east_inf, inf_assoc]

omit [R.Coherent] in
lemma profit_lift (F : Manifest V) (T : R.Bundle) :
    (F.lift T).profit (F.lift T).win = F.profit F.win * T.rank := by
  rw [← rank_top, ← profit_tile, tile_east]
  rfl

lemma budget {F : Manifest V} (hf : F.Permit S) (ht : T.Neutral)
    {z : (V.tensor T).Cut} (hz : S.Has z) {s : T.Cut} (hs : S.Has (north V s))
    (d : z ⊓ north V s = ⊥) :
    ∑ i, rk (east T (F.x i) ⊓ z) ≤ F.t * rk z + F.profit F.win * slack s := by
  obtain ⟨hw,max⟩ := hf ht
  have add : S.Has (tile F.win s) := by rw [tile_inf]; exact S.inf hw hs
  have dis : z ⊓ tile F.win s = ⊥ := by
    rw [tile_inf]
    exact le_bot_iff.mp ((inf_le_inf le_rfl inf_le_right).trans_eq d)
  have h := ((F.lift T).profit_sup dis).trans (max _ (S.sup hz add))
  rw [profit_tile, profit_lift] at h
  apply sub_le_iff_le_add'.mp
  change (F.lift T).profit z ≤ _
  rw [slack,mul_sub]
  exact le_sub_iff_add_le.mpr h

end Manifest

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
