module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Basic.ENNReal.Inv

/-!
# Finite distance-price regularization and elementary penalty calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter
open scoped Topology ENNReal

namespace Corner


theorem cheap {v c : ℝ≥0∞} (hc : v < c) {t : ℝ≥0∞} (ht : t ≠ ∞) :
    ∃ b > v, ∃ ε > 0, ∀ p d : ℝ≥0∞, d < ε → p < b → p + t * d < c := by
  obtain ⟨a,ha,hac⟩ := exists_between hc
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have ht' : t+1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ht, ENNReal.one_ne_top⟩
  refine ⟨b,hb,(a-b)/(t+1), ENNReal.div_pos (tsub_pos_of_lt hba).ne' ht', ?_⟩
  intro p d hd hp
  refine lt_of_le_of_lt (add_le_add hp.le (mul_le_mul' (le_self_add : t ≤ t+1) hd.le)) ?_
  rw [ENNReal.mul_div_cancel (by simp) ht', add_tsub_cancel_of_le hba.le]
  exact hac

theorem expensive {v c ε : ℝ≥0∞} (hc : v < c) (hε : 0 < ε) :
    ∃ b > v, ∃ t ≠ ∞, ∀ p d : ℝ≥0∞, p + t * d < b → d < ε ∧ p < c := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  obtain ⟨a,ha,haε⟩ := exists_between hε
  refine ⟨b,hb,b/a, ENNReal.div_ne_top (hbc.trans_le le_top).ne ha.ne', ?_⟩
  intro p d h
  refine ⟨?_, lt_of_le_of_lt le_self_add (h.trans hbc)⟩
  by_contra! he
  have := mul_le_mul_right (haε.le.trans he) (b/a)
  rw [ENNReal.div_mul_cancel ha.ne' (haε.trans_le le_top).ne] at this
  exact h.not_ge (this.trans le_add_self)

variable {S : UnitPP ℝ} (h : S.Height) (t : ℝ≥0∞)
local notation "P" => S.pred Mat.one

def soft (x : P) : ℝ≥0∞ :=
  ⨅ y, h y + t * edist x y

theorem soft_le (x y : P) : soft h t x ≤ h y + t * edist x y :=
  iInf_le (fun y => h y + t * edist x y) y

theorem soft_le_self (x : P) : soft h t x ≤ h x := by simpa using soft_le h t x x

theorem finite (ht : t ≠ ∞) (x : P) : soft h t x ≠ ∞ := by
  refine ne_of_lt ((soft_le h t x ⊥).trans_lt ?_)
  rw [h.bot, zero_add]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ht) (edist_lt_top ..)

theorem soft_submod (x y : P) :
    soft h t (x ⊔ y) + soft h t (x ⊓ y) ≤ soft h t x + soft h t y := by
  rw [soft.eq_def h t x, ENNReal.iInf_add]
  refine le_iInf fun a => ?_
  rw [soft.eq_def h t y, ENNReal.add_iInf]
  refine le_iInf fun b => ?_
  refine (add_le_add (soft_le h t _ (a ⊔ b)) (soft_le h t _ (a ⊓ b))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (h a), ← mul_add, ← mul_add]
  refine add_le_add (h.submod ..) (mul_le_mul_right ?_ t)
  simp only [edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
  exact ENNReal.ofReal_le_ofReal (dist_sup_add_dist_inf ..)

theorem clip (x z : P) (hle : x ≤ z) (hz : h z = 0) {n b : ℝ≥0∞} (hn : n ≠ ∞)
    (hb : n * soft h t x < b) :
    ∃ y ≤ z, n * h y + t * (n * edist x y) < b := by
  rw [soft, ENNReal.mul_iInf (fun e => False.elim (hn e)), iInf_lt_iff] at hb
  obtain ⟨a,ha⟩ := hb
  refine ⟨a ⊓ z, inf_le_right, ?_⟩
  rw [mul_left_comm, ← mul_add]
  refine lt_of_le_of_lt (mul_le_mul_right (add_le_add ?_ (mul_le_mul_right ?_ _)) _) ha
  · have h0 := h.submod a z
    rw [hz, add_zero] at h0
    exact le_add_self.trans h0
  · rw [edist_dist, edist_dist]
    have h0 := dist_sup_add_dist_inf x z a z
    rw [dist_self, add_zero, inf_eq_left.mpr hle] at h0
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left dist_nonneg).trans h0)

theorem soft_add {x y z w : P} (hx : x ≤ z) (hy : y ≤ w) (hd : Disjoint z w)
    (hz : h z = 0) (hw : h w = 0) :
    soft h t (x ⊔ y) = soft h t x + soft h t y := by
  refine le_antisymm (le_self_add.trans (soft_submod ..)) ?_
  have hz0 := nonpos_iff_eq_zero.mp ((soft_le_self h t z).trans hz.le)
  have hw0 := nonpos_iff_eq_zero.mp ((soft_le_self h t w).trans hw.le)
  have h₁ := soft_submod h t (x ⊔ y) z
  rw [hz0, add_zero, sup_inf_assoc_of_le y hx,
    (hd.symm.mono_left hy).eq_bot, sup_bot_eq] at h₁
  have e : x ⊔ y ⊔ z = y ⊔ z := by rw [sup_comm x, sup_assoc, sup_eq_right.mpr hx]
  rw [e, add_comm] at h₁
  have h₂ := soft_submod h t (y ⊔ z) w
  rw [sup_inf_assoc_of_le z hy, hd.eq_bot, sup_bot_eq, hw0, add_zero] at h₂
  exact (add_le_add le_rfl (le_add_self.trans h₂)).trans h₁

end Corner
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
