module
public import OAI.NumberTheory.BSD.Prob.Penalty.OK

/-!
# Invariance and monotonicity of pressures under recombining charges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

namespace Penalty
variable {L : Type*}

open Classical in
/-- Total charge on a target. -/
def charge (p : Penalty L) (x : L) : ℝ :=
  p.sum (fun y => if y = x then 1 else 0)

theorem charge_nonneg (p : Penalty L) (x) : 0 ≤ p.charge x :=
  p.sum_nonneg fun _ _ => by split; exact zero_le_one; exact le_rfl

@[simp] theorem charge_zero (x : L) : (0 : Penalty L).charge x = 0 := rfl
@[simp] theorem charge_add (p q : Penalty L) (x) :
    (p + q).charge x = p.charge x + q.charge x := add_sum ..

@[simp] theorem charge_self (c : ℝ) (x : L) :
    (one c x).charge x = max c 0 := by simp [charge]
theorem charge_other (c : ℝ) {x y : L} (h : y ≠ x) :
    (one c y).charge x = 0 := by simp [charge, h]

end Penalty

namespace PressureAx

open Penalty

variable {L : Type*} [Min L] [Max L] [Bot L] [Top L]
  {r : L → ℝ} {W : ℝ → Penalty L → ℝ}
  (h : PressureAx r W)
include h

private theorem collect (p : Penalty L) (x : L) (t : ℝ) :
    ∃ q : Penalty L,
      (∀ f, p.sum f = p.charge x * f x + q.sum f) ∧
      ∀ s, W t (p + s) = W t (one (p.charge x) x + (q + s)) := by
  induction p using Penalty.induction with
  | zero => exact ⟨0, by simp, by simp [h.zero_charge]⟩
  | cons a ha y p ih =>
    obtain ⟨q,e,hq⟩ := ih
    rw [charge_add]
    by_cases hy : y = x
    · subst y
      rw [charge_self, max_eq_left ha]
      refine ⟨q, fun f => ?_, fun s => ?_⟩
      · rw [add_sum, one_sum, max_eq_left ha, e, add_mul, add_assoc]
      · rw [h.swap, add_assoc, hq, ← add_assoc, ← add_assoc, h.swap,
          add_assoc, add_assoc (one (p.charge x) x),
          h.merge t ha (p.charge_nonneg x)]
    · rw [charge_other a hy, zero_add]
      refine ⟨q + one a y, fun f => ?_, fun s => ?_⟩
      · rw [add_sum, e, add_sum, add_comm, add_assoc]
      · rw [h.swap, add_assoc, hq, add_assoc q]

private theorem extract (p : Penalty L) (x : L) (t : ℝ)
    {b : ℝ} (hb : 0 ≤ b) (le : b ≤ p.charge x) :
    ∃ q : Penalty L,
      (∀ f, p.sum f = (one b x + q).sum f) ∧
      ∀ s, W t (p + s) = W t (one b x + q + s) := by
  obtain ⟨q,e,hq⟩ := collect h p x t
  refine ⟨one (p.charge x - b) x + q, fun f => ?_, fun s => ?_⟩
  · rw [e, add_sum, one_sum, add_sum, one_sum, max_eq_left hb,
      max_eq_left (sub_nonneg.mpr le), ← add_assoc, ← add_mul, add_sub_cancel]
  · rw [hq, add_assoc, add_assoc, h.merge t hb (sub_nonneg.mpr le), add_sub_cancel]

theorem antitone_charge (t : ℝ) {p q : Penalty L}
    (he : ∀ x, p.charge x ≤ q.charge x) :
    W t q ≤ W t p := by
  suffices ∀ s, W t (q + s) ≤ W t (p + s) by simpa using this 0
  induction p using Penalty.induction generalizing q with
  | zero => simpa using h.add_le t q
  | cons a ha x p ih =>
    have : a ≤ q.charge x := by
      apply le_trans _ (he x)
      rw [charge_add, charge_self, max_eq_left ha]
      exact le_add_of_nonneg_right (p.charge_nonneg x)
    obtain ⟨q',e,hq⟩ := extract h q x t ha this
    intro s
    rw [hq, h.swap, h.swap _ _ p, add_assoc, add_assoc]
    refine ih (fun y => ?_) _
    specialize he y
    have eq : q.charge y = (one a x + q').charge y := e _
    rwa [eq, charge_add, charge_add, add_le_add_iff_left] at he

theorem congr_charge (t : ℝ) {p q : Penalty L}
    (he : ∀ x, p.charge x = q.charge x) :
    W t p = W t q := le_antisymm
  (h.antitone_charge t fun x => (he x).ge)
  (h.antitone_charge t fun x => (he x).le)

theorem congr_sum (t : ℝ) {p q : Penalty L}
    (he : ∀ f, p.sum f = q.sum f) :
    W t p = W t q := h.congr_charge t fun _ => he _

end PressureAx
end OAI.NumberTheory.BSD
