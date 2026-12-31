module

public import OAI.NumberTheory.Langlands.BlochKato.Gesture
public import OAI.NumberTheory.Langlands.BlochKato.Trim
public import OAI.NumberTheory.Langlands.CellFrame.FrameSplit
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Biscore.BiscorePair
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Weighted coordinate flats split

A Euclidean coordinate flat through zero in a score cone supplies
commuting biscores. In particular each finite list of clipped finite-step
scores of flat points has a common frame.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Gesture.Flat

variable {I E : Type} [Fintype I] [CompleteLattice E] [Ranked E] [CutOK E]
variable {w : I → ℝ} {u : (I → ℝ) → Score2 E} (h : Flat w u)

include h

theorem pair (x y : I → ℝ) :
    (u x).pair (u y) = ∑ i, w i * (x i * y i) := by
  rw [← Score2.pairing_eq, pairing, ← h.zero, h.sq, h.sq, h.sq, div_eq_mul_inv,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.zero_apply]; ring

theorem add (x y : I → ℝ) : u (x + y) = u x + u y := by
  rw [← Score2.coneAdd_eq, ← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ((dist_coneAdd_sq_le ..).trans_eq ?_) (sq_nonneg _)
  rw [← h.zero, h.sq, h.sq, Score2.pairing_eq, Score2.pairing_eq, h.pair, h.pair,
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by simp only [Pi.add_apply, Pi.zero_apply]; ring

theorem smul (x : I → ℝ) {t : ℝ} (ht : 0 ≤ t) : u (t • x) = (u x).scale t := by
  rw [← Score2.dilate_eq, ← one_dilate (u (t • x)), ← dist_eq_zero, ← sq_eq_zero_iff,
    dist_dilate_sq _ _ zero_le_one ht, ← h.zero, h.sq, h.sq, Score2.pairing_eq, h.pair,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring

/-- Opposite measurement from the two points. -/
@[expose]
def pairFlag (h : Flat w u) (x : I → ℝ) : Biscore E where
  pos := u x
  neg := u (-x)
  opp := by
    have : u x + u (-x) = 0 := by rw [← h.add, add_neg_cancel, h.zero]
    exact congrArg Score2.toScore this

theorem respects (x y : I → ℝ) : (h.pairFlag x).Respects (u y) := by
  rw [Biscore.respects_iff_pair (u x).l2 (u (-x)).l2 (u y).l2]
  change (u x).pair (u y) + (u (-x)).pair (u y) = 0
  simp [h.pair]

theorem commute (x y : I → ℝ) : (h.pairFlag x).Comm (h.pairFlag y) :=
  ⟨h.respects _ _, h.respects _ _⟩

open Set

theorem displays {x y} (hy : Trim (u x) y) :
    CellFrame.DisplaysFrom (range h.pairFlag) y := by
  refine ⟨hy.step, _, mem_range_self x, ?_, hy.cut⟩
  rintro _ ⟨z, rfl⟩
  exact h.commute _ _

theorem exists_frame {J : Type*} [Finite J] {x : J → I → ℝ} {y : J → Score2 E}
    (hy : ∀ j, Trim (u (x j)) (y j)) :
    ∃ (κ : Type) (_ : Fintype κ) (B : CellFrame E κ), ∀ j, ∃ g, B.point g = y j := by
  obtain ⟨κ, i, B, p, -, -, r⟩ := (CellFrame.ready_oneCell _).extend y (fun j => h.displays (hy j))
  exact ⟨κ, i, B, r⟩

end OAI.NumberTheory.Langlands.BlochKato.Gesture.Flat
