module

public import OAI.NumberTheory.EllipticRank.Inv.API.Slots
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {ι : Type*} [Fintype ι] {f g : ι → ℝ} {r : ℝ}

theorem sum_bound (h : ∀ i, f i ≤ r) :
    ∑ i, f i ≤ Fintype.card ι * r :=
  (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans_eq (by simp)

theorem abs_sum_bound (h : ∀ i, |f i| ≤ r) :
    |∑ i, f i| ≤ Fintype.card ι * r :=
  (Finset.abs_sum_le_sum_abs ..).trans (sum_bound h)

theorem sum_err (h : ∀ i, |f i - g i| ≤ r) :
    |∑ i, f i - ∑ i, g i| ≤ Fintype.card ι * r := by
  rw [← Finset.sum_sub_distrib]; exact abs_sum_bound h

theorem sum_add_err (h : ∀ i, f i ≤ g i + r) :
    ∑ i, f i ≤ ∑ i, g i + Fintype.card ι * r :=
  (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp [Finset.sum_add_distrib])

variable {T : Type*} {l : SlotList T}

theorem abs_total_bound {f : T → ℝ} (h : l.All fun i => |f i| ≤ r) :
    |l.total f| ≤ l.size * r :=
  abs_sum_bound h

theorem total_err {f g : T → ℝ} (h : l.All fun i => |f i - g i| ≤ r) :
    |l.total f - l.total g| ≤ l.size * r :=
  sum_err h

end OAI.NumberTheory.EllipticRank.Inv.Palette
