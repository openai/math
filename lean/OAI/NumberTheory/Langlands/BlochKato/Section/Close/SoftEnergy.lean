module

public import OAI.NumberTheory.Langlands.Degree.RegularCut
public import OAI.NumberTheory.Langlands.DegreeAlgebra
import OAI.NumberTheory.Langlands.Degree.EnergyProfit
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Stability of regularity under Lipschitz degree changes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] {D E : Degree L} {x y : L}

/-- Degrees differing by a Lipschitz function. -/
def Close (D E : Degree L) : Prop :=
  ∃ (c : ℝ) (q : L → ℝ), (∀ x, E x = D x + ↑(q x)) ∧
    ∀ x y, q x - q y ≤ c * rdist x y

namespace Close

lemma symm (h : Close D E) : Close E D := by
  obtain ⟨c,q,k,le⟩ := h
  refine ⟨c, fun x => -q x, fun x => ?_, fun x y => ?_⟩
  · rw [k, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  · rw [rdist_comm]
    linarith [le y x]

lemma add (h : Close D E) {D' E'} (h' : Close D' E') : Close (D+D') (E+E') := by
  obtain ⟨c,q,k,le⟩ := h
  obtain ⟨c',q',k',le'⟩ := h'
  refine ⟨c+c', fun x => q x + q' x, fun x => ?_, fun x y => ?_⟩
  · rw [Degree.add_apply, Degree.add_apply, k, k', add_add_add_comm, EReal.coe_add]
  · linarith [le x y, le' x y]

lemma finite (h : Close D E) : E x ≠ ⊥ ↔ D x ≠ ⊥ := by
  obtain ⟨_,_,k,_⟩ := h
  simp [k]

lemma smul (h : Close D E) (a : ℝ≥0) : Close (a • D) (a • E) := by
  obtain ⟨c,q,k,le⟩ := h
  refine ⟨a*c, fun x => a*q x, fun x => ?_, fun x y => ?_⟩
  · rw [Degree.smul_apply, Degree.smul_apply, k, EReal.coe_mul,
      EReal.left_distrib_of_nonneg_of_ne_top (by simp) (by simp)]
  · rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le x y) a.coe_nonneg

variable [CutOK L]

lemma slice (h : Close D E) (xy : x ≤ y) (dx : D x ≠ ⊥) (dy : D y ≠ ⊥) :
    Close (L := RankIcc xy) (D.slice' xy) (E.slice' xy) := by
  have ex := h.finite.mpr dx
  have ey := h.finite.mpr dy
  obtain ⟨c,q,k,le⟩ := h
  refine ⟨c, fun z => q z.val - q x, fun z => ?_, fun z w => ?_⟩
  · rw [E.slice'_apply ex ey, D.slice'_apply dx dy, k, k x, EReal.coe_sub,
      EReal.add_sub_add_comm (by simp) (by simp)]
  · rw [RankIcc.rdist_eq_val]
    linarith [le z.val w.val]

private lemma profit_le {q : L → ℝ} (k : ∀ x, E x = D x + ↑(q x)) (s t b : ℝ)
    (m : ∀ x, q x + (s-t)*rk x ≤ b) : E.profit t ≤ D.profit s + b := by
  refine Degree.profit_le _ fun x => ?_
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add (D.net_le_profit s x) le_rfl)
  rw [Degree.net, Degree.net, k, sub_eq_add_neg, sub_eq_add_neg,
    add_assoc, add_assoc, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith [m x]))

lemma energy (h : Close D E) (d : D.energy ≠ ∞) : E.energy ≠ ∞ := by
  obtain ⟨c,q,k,le⟩ := h
  rw [Degree.energy_ne_top] at d ⊢
  rw [E.hn_l2_iff]
  have light (s) := (Degree.hn_l2_iff _).mp (D.energy_add_flat s d).1
  constructor
  · refine lt_of_le_of_lt (E.gainEnergy_le _ (fun t => ?_)) (light c).1
    have zero : q ⊥ = 0 := by simpa using (k ⊥).symm
    rw [Degree.profit_add_flat]
    refine (profit_le k _ _ 0 ?_).trans (add_zero _).le
    intro x
    have b := le x ⊥
    rw [zero, rdist_comm, rdist_of_le bot_le, rk_bot] at b
    linarith
  · refine lt_of_le_of_lt (E.lossEnergy_le _ (fun t => ?_)) (light (-c)).2
    have e : E.total = D.total + q ⊤ := by
      apply EReal.coe_eq_coe_iff.mp
      rw [EReal.coe_add, D.coe_total, E.coe_total, k]
    rw [Degree.loss, Degree.loss, Degree.profit_add_flat, Degree.total_add, Degree.total_flat]
    have g := profit_le k (-t - -c) (-t) (q ⊤ + c * rk (⊤ : L)) (by
      intro x
      have b := le x ⊤
      rw [rdist_of_le le_top] at b
      linarith)
    linarith

lemma regular (h : Close D E) (g : D.Regular x) : E.Regular x := by
  refine ⟨h.finite.mpr g.finite, ?_, ?_⟩
  · rw [← Degree.energy_ne_top]
    exact (h.slice _ D.bot_ne_bot g.finite).energy ((Degree.energy_ne_top _).mpr g.low)
  · rw [← Degree.energy_ne_top]
    exact (h.slice _ g.finite D.top_ne_bot).energy ((Degree.energy_ne_top _).mpr g.high)

lemma regular_iff (h : Close D E) : D.Regular x ↔ E.Regular x :=
  ⟨h.regular,h.symm.regular⟩

end Close

end OAI.NumberTheory.Langlands.BlochKato.Section
