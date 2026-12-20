module

public import OAI.NumberTheory.EllipticRank.Inv.Price.Rate
public import OAI.NumberTheory.EllipticRank.Inv.Price.Fog

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
open OAI.NumberTheory.RankCircuits.Flow

open Gems

variable {P : Palette} {E : P.Extra} {w : P.Wallet}

variable {α K I : Shape P.g}

/-- Discrepancy with rate error buffers; nonnegative under soundness and availability. -/
def delta (w : P.Wallet) (x y : Bundle P.W α) :=
  2 * w.q.diff x y - wr x - wr y + 10 * (we x + we y)

namespace Sound

variable (hw : Sound E w)
include hw

theorem delta_nn (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    0 ≤ w.delta x y := by
  unfold delta
  cash only [hw.diff_lower x y h,hw.diff_lower y x h.swap,hw.invariant.diff_comm x y,
    we_nn x,we_nn y]

theorem delta_ge (x y : Bundle P.W α) (h : w.Has (x.slots.prod y.slots)) :
    w.q.diff x y - wr y + we y ≤ w.delta x y := by
  unfold delta
  cash only [hw.diff_lower y x h.swap,hw.invariant.diff_comm x y,we_nn x,we_nn y]

theorem delta_comm (x y : Bundle P.W α) : w.delta x y = w.delta y x := by
  unfold delta
  cash only [hw.invariant.diff_comm x y]

theorem proj_exchange (x y : Bundle P.W (K.prod I))
    (h : w.Has (x.slots.prod y.slots)) (v) {a : ℝ} (ha : 0 ≤ a) :
    w.q.cost v (x.proj 0 a) ≤
      w.q.cost v (y.proj 0 a) + a * (w.q.diff x y - wr y + we y) := by
  let π (u : (K.prod I).Label) (j) := (u j).2
  refine hw.contaminate x y h v π ?_ a ha

  intro x₁ x₂ y₁ y₂ h₁ h₂
  have e : π x₁ - π y₁ = π x₂ - π y₂ := congrArg π h₂
  rw [h₁] at e
  exact sub_left_injective e

theorem rebate_nn (x : Bundle P.W (K.prod I)) (h : w.Has x.slots) (a : ℝ) :
    0 ≤ w.q.rebate a x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (P.wt_nn _)
    (sub_nonneg.mpr (hw.tap_cool x.ctx h _ (fun u j => (u j).2) a))

/-- Discrepancy controls rebate loss: one direction of projection read comparison
for hot, opposite direction for cold. -/
theorem rebate_exchange (x y : Bundle P.W (K.prod I))
    (h : w.Has (x.slots.prod y.slots)) :
    w.q.rebate P.s.B y ≤ w.q.rebate P.s.B x + (P.s.l : ℝ)^2 * w.delta x y := by
  have b := P.s.B_pos.le
  have wt : (∑ v, P.K.wt v) * (P.s.B * w.delta x y) ≤ (P.s.l : ℝ)^2 * w.delta x y := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw.delta_nn x y h)
    pay [b,P.s.B_le,P.wt_le,hw.delta_nn x y h]
  refine le_trans ?_ (add_le_add le_rfl wt)
  unfold Db.rebate
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (P.wt_nn v)
  cash only [hw.proj_exchange x y h (some v) b,hw.proj_exchange y x h.swap none b,
    hw.invariant.diff_comm x y,we_nn x,we_nn y,b] unfold [delta]

end Sound
end OAI.NumberTheory.EllipticRank.Inv.Palette.Wallet
