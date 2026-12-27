module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Control

/-! # Advances on words -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open P3.Stars

variable {P : Config} {a b : Test P}

namespace Step
variable (e : Step P a b)

lemma advances_of_eq (h : a.center = b.center) : e.advances = {0} :=
  _root_.ite_eq_left h

lemma advances_of_ne (h : a.center ≠ b.center) :
    e.advances = Function.support (b.wind a.center) :=
  _root_.ite_eq_right h

lemma lo_eq_zero (h : a.center = b.center) : e.lo = 0 := by simp [lo, advances_of_eq _ h]
lemma hi_eq_zero (h : a.center = b.center) : e.hi = 0 := by simp [hi, advances_of_eq _ h]

lemma compact_closure_advances : IsCompact (closure e.advances) := by
  unfold advances
  split
  · simp
  · exact Window.compact _

lemma advances_subset : e.advances ⊆ Set.Icc e.lo e.hi := fun _ hx =>
  ⟨csInf_le (e.compact_closure_advances.bddBelow.mono subset_closure) hx,
    le_csSup (e.compact_closure_advances.bddAbove.mono subset_closure) hx⟩

lemma closure_advances_subset : closure e.advances ⊆ Set.Icc e.lo e.hi :=
  closure_minimal e.advances_subset isClosed_Icc

lemma lo_le_hi : e.lo ≤ e.hi := by
  rcases Set.eq_empty_or_nonempty e.advances with h | ⟨x,hx⟩
  · simp [lo, hi, h]
  · exact (e.advances_subset hx).1.trans (e.advances_subset hx).2

lemma lo_add_slow_nonneg (h : -0.1 ≤ e.lo) : 0 ≤ e.lo + e.slow := by
  unfold slow
  split
  · rename_i g
    rcases g with g|g
    · simp [e.lo_eq_zero g]
    · push_cast; linarith
  · push_cast; linarith

lemma changes_bound (h : -0.1 ≤ e.lo) :
    4 * (e.changes : ℝ) ≤ e.lo + 4.1 * e.slow := by
  by_cases g : a.center = b.center
  · simp [changes,slow,g,e.lo_eq_zero g]
  simp only [changes,slow,g,false_or,_root_.ite_false]
  split <;> push_cast <;> linarith

end Step

lemma weight_lo_le_hi (w : Word (Step P) a b) :
    w.weight Step.lo ≤ w.weight Step.hi := by
  induction w with
  | nil => simp
  | snoc p e ih => exact add_le_add ih e.lo_le_hi

lemma weight_lo_add_slow_nonneg (w : Word (Step P) a b)
    (h : w.All (fun e => -0.1 ≤ e.lo)) :
    0 ≤ w.weight Step.lo + w.weight Step.slow := by
  induction w with
  | nil => simp
  | snoc p e ih =>
    specialize ih h.1
    simp only [Word.weight, Nat.cast_add]
    linarith [e.lo_add_slow_nonneg h.2]

lemma weight_hi_add_slow_nonneg (w : Word (Step P) a b)
    (h : w.All (fun e => -0.1 ≤ e.lo)) :
    0 ≤ w.weight Step.hi + w.weight Step.slow :=
  (weight_lo_add_slow_nonneg w h).trans (add_le_add (weight_lo_le_hi w) le_rfl)

lemma weight_changes_bound (w : Word (Step P) a b)
    (h : w.All (fun e => -0.1 ≤ e.lo)) :
    4 * ((w.weight Step.changes : ℕ) : ℝ) ≤ w.weight Step.lo + 4.1 * w.weight Step.slow := by
  induction w with
  | nil => simp
  | snoc p e ih =>
    specialize ih h.1
    simp only [Word.weight, Nat.cast_add]
    linarith [e.changes_bound h.2]

namespace GoodWord

variable {w : Word (Step P) a b} {S : Set Window} {l N k : ℕ} {d D : ℝ}
variable (h : GoodWord S l N k d D w)
include h

lemma stable_lo : w.All (fun e => -0.1 ≤ e.lo) := h.stable.imp fun _ => And.left

lemma delay_le : d ≤ D := h.lo.trans ((weight_lo_le_hi w).trans h.hi)

lemma changes_bound : 4 * ((w.weight Step.changes : ℕ) : ℝ) ≤ D + 4.1 * k :=
  (weight_changes_bound w h.stable_lo).trans
    (add_le_add ((weight_lo_le_hi w).trans h.hi)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.slow) (by norm_num)))

end GoodWord

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
