module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Guard
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The three Čech charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

/-- Two distinct anchor primes. -/
structure Anchor where
  p : Nat.Primes
  q : Nat.Primes
  ne : p ≠ q

inductive Page | left | right | both

open Page

def Page.span : Page → ℝ → ℕ → ℝ
  | left, w, n | right, w, n => w + n
  | both, w, n => w + 2*n

theorem Page.mono (r : Page) {u v} (h : u ≤ v) (n) :
    r.span u n ≤ r.span v n := by
  cases r <;> exact add_le_add h le_rfl

theorem Page.grid (r : Page) {u v w z} (h : u + z = v + w) (n) :
    r.span u n + r.span z n = r.span v n + r.span w n := by
  cases r <;> simp only [span] <;> linarith

theorem Page.base (r : Page) (w n) : w ≤ r.span w n := by
  cases r <;> simp only [span] <;> exact le_add_of_nonneg_right (by positivity)

theorem margin (w n) : left.span w n ≤ both.span w n := by
  simp only [Page.span]
  linarith [(n.cast_nonneg (α := ℝ))]

theorem Page.tends (r : Page) (w) : Tendsto (r.span w) atTop atTop := by
  have h : Tendsto (left.span w) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  cases r
  · exact h
  · exact h
  · exact tendsto_atTop_mono (margin w) h

def Page.slot (r : Page) (w n) : Guard (r.span w n) := guardAt _

def middle (w : ℝ) (n : ℕ) := guardAt (w + 2*n + 1)

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)

variable (d : Anchor)

def roll (w : ℝ) (n : ℕ) :
    (r : Page) → Mor (k.obj (r.slot w n)) (k.obj (r.slot w (n+1)))
  | left => k.step d.p _ _
  | right => k.step d.q _ _
  | both => k.step d.p _ (middle w n) ≫ₐ k.step d.q _ _

theorem roll_push (r : Page) (w n) {X} (S : Sb (i X)) :
    (k.roll d w n r ▷ₐ X).push (k.mask (r.slot w n) S) ≤ k.mask (r.slot w (n+1)) S := by
  have h : left.span w n ≤ left.span w (n+1) := by simp [Page.span]
  cases r
  · exact k.step_push d.p (left.slot w n) (left.slot w (n+1)) h _
  · exact k.step_push d.q (right.slot w n) (right.slot w (n+1)) h _
  · rw [roll, wr_seq, Mor.seq_push]
    refine (Mor.push_mono _ (k.step_push _ _ _ (by simp [Page.span]) _)).trans
      (k.step_push _ _ _ ?_ _)
    simp [Page.span]
    linarith

theorem step_roll (p) (r : Page) {u v} (h : u ≤ v) (n) :
    k.step p (r.slot u n) (r.slot v n) ≫ₐ k.roll d v n r =
      k.roll d u n r ≫ₐ k.step p _ _ := by
  cases r
  · rw [roll,roll]
    exact k.step_comm _ _ _ _ _ _ (left.mono h n) (by simp [Page.span])
      (by simp [Page.span]; ring)
  · rw [roll,roll]
    exact k.step_comm _ _ _ _ _ _ (right.mono h n) (by simp [Page.span])
      (by simp [Page.span]; ring)
  · rw [roll,roll, ← Mor.seq_assoc, k.step_comm p d.p _ _ (middle u n) _
      (both.mono h n) (by simp [Page.span]) (by simp [Page.span]; ring)]
    rw [Mor.seq_assoc,Mor.seq_assoc,
      k.step_comm p d.q _ _ (both.slot u (n+1)) _ (by linarith)
        (by simp [Page.span]; linarith) (by simp [Page.span]; ring)]

theorem left_roll (w n) :
    k.step d.q (left.slot w n) (both.slot w n) ≫ₐ k.roll d w n both =
      k.roll d w n left ≫ₐ k.step d.q _ _ := by
  rw [roll,roll,← Mor.seq_assoc, k.step_comm d.q d.p _ _ (left.slot w (n+1)) _
    (margin w n) (by simp [Page.span]) (by simp [Page.span]; ring),
    Mor.seq_assoc, k.step_trans _ _ _ _ (by simp [Page.span]; linarith)
      (by simp [Page.span]; linarith)]

theorem right_roll (w n) :
    k.step d.p (right.slot w n) (both.slot w n) ≫ₐ k.roll d w n both =
      k.roll d w n right ≫ₐ k.step d.p _ _ := by
  rw [roll,roll,← Mor.seq_assoc, k.step_trans _ (right.slot w n)
    _ _ (margin w n) (by simp [Page.span])]
  exact k.step_comm _ _ _ _ _ _ (by simp [Page.span]; linarith)
    (by simp [Page.span]) (by simp [Page.span]; ring)


end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
