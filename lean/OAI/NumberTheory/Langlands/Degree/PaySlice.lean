module

public import OAI.NumberTheory.Langlands.Degree.Pay
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Upside of slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L) {a b c x y : L}

variable (h : a ≤ b) (ha : D.Paid a) (hb : D.Paid b)

variable [CutOK L]

theorem paid_slice (z : RankIcc h) :
    (D.slice h ha hb).Paid z ↔ D.Paid z.val :=
  D.slice_ne_bot_iff ..

theorem gain_slice (t : ℝ) (z : RankIcc h) (hz : D.Paid z.val) :
    (D.slice h ha hb).gain t z = D.gain t z.val - D.gain t a := by
  rw [← EReal.coe_eq_coe_iff, coe_gain _ _ ((D.paid_slice _ _ _ _).mpr hz),
    EReal.coe_sub, D.coe_gain _ hz, D.coe_gain _ ha, reward_eq_net,
    reward_eq_net, net_slice]

theorem upside_slice (t : ℝ) {u v : RankIcc h} (hu : D.Paid u.val) (huv : u ≤ v) :
    (D.slice h ha hb).upside u v t = D.upside u.val v.val t := by
  apply le_antisymm
  · apply upside_le _ ((D.paid_slice _ _ _ _).mpr hu) huv
    intro z hz huz hzv
    have hz' := (D.paid_slice _ _ _ _).mp hz
    rw [D.gain_slice _ _ _ _ _ hu, D.gain_slice _ _ _ _ _ hz', sub_sub_sub_cancel_right]
    exact D.le_upside t hz' huz hzv
  · apply D.upside_le hu huv
    intro x hx hux hxv
    let z : RankIcc h := ⟨x, u.lower.trans hux, hxv.trans v.upper⟩
    have hr := (D.slice h ha hb).le_upside t
      ((D.paid_slice _ _ _ z).mpr hx) (show u ≤ z from hux) (show z ≤ v from hxv)
    rw [D.gain_slice _ _ _ _ _ hu, D.gain_slice _ _ _ _ z hx,
      sub_sub_sub_cancel_right] at hr
    exact hr

theorem upside_eq_profit (t : ℝ) :
    D.upside a b t = (D.slice h ha hb).profit (-t) := by
  rw [← capacity_top, ← upside_bot, D.upside_slice _ _ _ _ ha bot_le]
  rfl

open Filter
open scoped Topology

include h ha hb in
theorem tendsto_upside : Tendsto (D.upside a b) atBot (𝓝 0) := by
  rw [show D.upside a b = (D.slice h ha hb).profit ∘ Neg.neg
    from funext (D.upside_eq_profit _ _ _)]
  exact (D.slice h ha hb).tendsto_profit_atTop.comp tendsto_neg_atBot_atTop

end OAI.NumberTheory.Langlands.Degree
