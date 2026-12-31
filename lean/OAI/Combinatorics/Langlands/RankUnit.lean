module

public import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Rank normalized principal interval
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

/-- A probability-normalized interval. -/
@[ext]
structure RankUnit {L : Type*} [LE L] (x : L) where
  val : L
  le : val ≤ x

namespace RankUnit

open NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] {x : L}

theorem val_injective : Function.Injective (@val _ _ x) := fun _ _ => RankUnit.ext

instance : Lattice (RankUnit x) where
  __ := PartialOrder.lift val val_injective
  sup a b := ⟨a.val ⊔ b.val, sup_le a.le b.le⟩
  inf a b := ⟨a.val ⊓ b.val, inf_le_left.trans a.le⟩
  le_sup_left _ _ := _root_.le_sup_left (α := L)
  le_sup_right _ _ := _root_.le_sup_right (α := L)
  inf_le_left _ _ := _root_.inf_le_left (α := L)
  inf_le_right _ _ := _root_.inf_le_right (α := L)
  sup_le _ _ _ := _root_.sup_le (α := L)
  le_inf _ _ _ := _root_.le_inf (α := L)

instance : BoundedOrder (RankUnit x) where
  bot := ⟨⊥, bot_le⟩
  top := ⟨x, le_rfl⟩
  bot_le _ := bot_le (α := L)
  le_top := RankUnit.le

@[simp] theorem val_bot : (⊥ : RankUnit x).val = ⊥ := rfl
@[simp] theorem val_top : (⊤ : RankUnit x).val = x := rfl

variable (a b : RankUnit x)

theorem le_iff : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

@[simp] theorem val_sup : (a ⊔ b).val = a.val ⊔ b.val := rfl
@[simp] theorem val_inf : (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- Restrict to the interval. -/
def cut (x y : L) : RankUnit x := ⟨y ⊓ x, inf_le_right⟩

@[simp] theorem val_cut (x y : L) : (cut x y).val = y ⊓ x := rfl
@[simp] theorem cut_val : cut x a.val = a := RankUnit.ext (inf_eq_left.mpr a.le)

variable [Ranked L] [CutOK L]

instance : Ranked (RankUnit x) where
  rk a := rk a.val / rk x
  rk_strictMono := by
    intro a b h
    have hh : rk a.val < rk b.val := rk_strictMono h
    have pos : 0 < rk x := ((rk_nonneg a.val).trans_lt hh).trans_le (rk_mono b.le)
    exact (div_lt_div_iff_of_pos_right pos).mpr hh
  rk_sup_add_rk_inf _ _ := by
    rw [← add_div, val_sup, val_inf, rk_sup_add_rk_inf, add_div]

instance : MetricSpace (RankUnit x) := Ranked.metricSpace _
instance : RankMetric (RankUnit x) := ⟨fun _ _ => rfl⟩

theorem rk_eq : rk a = rk a.val / rk x := rfl

theorem rk_top (hx : rk x ≠ 0) : rk (⊤ : RankUnit x) = 1 := div_self hx

theorem rk_val : rk a.val = rk x * rk a := by
  by_cases hx : rk x = 0
  · rw [hx, zero_mul]
    exact le_antisymm ((rk_mono a.le).trans_eq hx) (rk_nonneg _)
  rw [rk_eq, mul_div_cancel₀ _ hx]

theorem rdist_val : rdist a.val b.val = rk x * rdist a b := by
  rw [rdist_eq, rdist_eq, ← val_sup, ← val_inf, rk_val, rk_val, ← mul_sub]

theorem rdist_unit : rdist a b = rdist a.val b.val / rk x := by
  rw [rdist_eq, rk_eq, rk_eq, ← sub_div, rdist_eq, val_sup, val_inf]

instance : CompleteSpace (RankUnit x) := by
  let := Ranked.metricSpace L
  let k : NNReal := ⟨rk x, rk_nonneg _⟩
  have hl : LipschitzWith k (@val _ _ x) :=
    LipschitzWith.of_dist_le_mul (fun a b => (rdist_val a b).le)
  have ha : AntilipschitzWith k⁻¹ (@val _ _ x) :=
    AntilipschitzWith.of_le_mul_dist (fun a b => by
      rw [NNReal.coe_inv]
      exact ((rdist_unit a b).trans (div_eq_inv_mul ..)).le)
  have hr : Set.range (@val _ _ x) = Set.Icc ⊥ x := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨bot_le, a.le⟩
    · exact fun h => ⟨⟨y, h.2⟩, rfl⟩
  rw [completeSpace_iff_isComplete_range (ha.isUniformInducing hl.uniformContinuous), hr]
  exact isComplete_Icc_rk _ _

instance : RankCC (RankUnit x) := RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice (RankUnit x) := Ranked.completeLattice _

instance : CutOK (RankUnit x) where
  rk_bot := by rw [rk_eq, val_bot, rk_bot, zero_div]

end RankUnit

end OAI.Combinatorics.Langlands
