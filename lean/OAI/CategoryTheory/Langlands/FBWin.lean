module

public import OAI.NumberTheory.Langlands.Bundle
import OAI.NumberTheory.Langlands.ConcreteBasic
import Mathlib.Tactic.Linarith

/-! Basic identities of tail projections and prefix inclusions. -/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]
variable (B : FB C) {a b c : ℝ}

theorem down_trans (h : a ≤ b) (k : b ≤ c) :
    down B k ≫ₐ down B h = down B (h.trans k) :=
  (FB.tower B).trans h k

theorem epic_down (h : a ≤ b) : (down B h).Epic :=
  (FB.tower B).epic h

theorem exact_tau_down (h : a ≤ b) : ExactA (tau a _) (down B h) :=
  (FB.tower B).exact h

theorem down_up (h : a ≤ b) : down B h ≫ₐ up B h = tau (b-a) _ :=
  ((FB.tower B).prefix_exists h).choose_spec.1

theorem monic_up (h : a ≤ b) : (up B h).Monic :=
  ((FB.tower B).prefix_exists h).choose_spec.2

@[simp]
theorem down_rfl : down B (le_refl a) = aid _ :=
  (epic_down B (le_refl a)).cancel.mp (by rw [down_trans, Mor.seq_aid])

@[simp]
theorem up_rfl : up B (le_refl a) = aid _ := by
  simpa using down_up B (le_refl a)

theorem tau_win : tau a (win a B) = 0 := by
  simpa using (exact_tau_down B (le_refl a)).seq_eq_zero

theorem up_down (h : a ≤ b) : up B h ≫ₐ down B h = tau (b-a) _ := by
  apply (epic_down B h).cancel.mp
  rw [← Mor.seq_assoc, down_up, tau_nat]

theorem up_nat {B B' : FB C} (f : Mor B B') (h : a ≤ b) :
    up B h ≫ₐ (win b).map f = (win a).map f ≫ₐ up B' h := by
  apply (epic_down B h).cancel.mp
  rw [← Mor.seq_assoc, down_up, ← Mor.seq_assoc, down_nat, Mor.seq_assoc, down_up, tau_nat]

theorem up_trans (h : a ≤ b) (k : b ≤ c) :
    up B h ≫ₐ up B k = up B (h.trans k) := by
  apply (epic_down B (h.trans k)).cancel.mp
  rw [down_up, ← down_trans B h k, Mor.seq_assoc, ← Mor.seq_assoc (down B h), down_up, tau_nat,
    ← Mor.seq_assoc, down_up, ← tau_add (sub_nonneg.mpr k) (sub_nonneg.mpr h),
    sub_add_sub_cancel]

theorem exact_up_tau (h : a ≤ b) : ExactA (up B h) (tau a _) := by
  intro x
  constructor
  · intro hx
    rcases le_or_gt a 0 with ha|ha
    · rw [tau_nonpos ha, Mor.aid_apply] at hx
      exact ⟨0, by rw [Mor.map_zero, hx]⟩
    have k : b - a ≤ b := sub_le_self _ ha.le
    have he : down B k x = 0 := by
      apply monic_up B k
      rw [← Mor.seq_apply, down_up, sub_sub_cancel, hx, Mor.map_zero]
    obtain ⟨y, rfl⟩ := (exact_tau_down B k x).mp he
    exact ⟨down B h y, by rw [← Mor.seq_apply, down_up]⟩
  · rintro ⟨y,rfl⟩
    rw [← Mor.seq_apply, ← tau_nat, tau_win, Mor.zero_seq, Mor.zero_apply]

theorem el_win_of_nonpos (ha : a ≤ 0) (x : El (win a B)) : x = 0 := by
  rw [← Mor.aid_apply x, ← tau_nonpos ha, tau_win, Mor.zero_apply]

end OAI.CategoryTheory.Langlands
