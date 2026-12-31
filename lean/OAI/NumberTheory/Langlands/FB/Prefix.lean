module

public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Ring

/-!
# Linear growth implies prefix axiom
-/

public section

namespace OAI.NumberTheory.Langlands.FB

open scoped Ac

variable {C : Ac} [Abel C] [Tau C] [Measured C]

/-- For candidate windows of a formal bundle satisfying the tail axiom with linear
growth, the prefix axiom holds too. -/
theorem prefix_exists_linear (W : ℝ → C) (proj : ∀ {d e}, d ≤ e → Mor (W e) (W d))
    (ep : ∀ {d e} (h : d ≤ e), (proj h).Epic)
    (ex : ∀ {d e} (h : d ≤ e), ExactA (tau d (W e)) (proj h))
    (r : ℝ) (gr : ∀ d, len C (W d) = max d 0 * r)
    {d e : ℝ} (h : d ≤ e) : ∃ g, proj h ≫ₐ g = tau (e-d) (W e) ∧ g.Monic := by
  have add {c} (k : c ≤ e) : (len C).rk (tau c (W e)) + len C (W c) = len C (W e) := by
    simpa only [(len C).rk_epic (ep k)] using (len C).rk_add (ex k)
  have hz : tau e (W e) = 0 :=
    (len_faithful C).rk_eq_zero.mp (add_right_cancel ((add le_rfl).trans (zero_add _).symm))
  rcases le_total 0 d with hd | hd
  · have hcomp : tau d (W e) ≫ₐ tau (e-d) (W e) = 0 := by
      rw [← tau_add hd (sub_nonneg.mpr h), add_sub_cancel, hz]
    refine ⟨(ex h).desc (ep h) _ hcomp, ExactA.seq_desc .., ?_⟩
    apply (len_faithful C).monic_of_rk
    rw [← (len C).rk_epic_seq (ep h), ExactA.seq_desc]
    rw [eq_sub_of_add_eq (add (sub_le_self e hd))]
    rw [gr, gr, gr, max_eq_left hd, max_eq_left (hd.trans h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · refine ⟨0, ?_, (len_faithful C).monic_of_rk (by simp [gr, max_eq_right hd])⟩
    rw [Mor.seq_zero]
    rcases le_total 0 e with he | he
    · rw [sub_eq_add_neg, tau_add he (neg_nonneg.mpr hd), hz, Mor.zero_seq]
    · rw [tau_nonpos he] at hz
      rw [← Mor.seq_aid (tau _ _), hz, Mor.seq_zero]

end OAI.NumberTheory.Langlands.FB
