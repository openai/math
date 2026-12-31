module

public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.Sb.GradeCyl

/-!
# Repeated rectangle estimate

Rank exit inequality from a two-sided prior rectangle rule.
No regularity, degrees, or disjointness.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High

open Filter Topology

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] {X Y : C}

omit [Tensor C] [TensorMeasured C] in
private lemma last (U : Sb X) : gap U ⊥ = rk U := by
  rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero]

lemma testBox (U A : Sb X) (V B : Sb Y) :
    gap (U.tensor V) (A.boxPlus B) = gap U A * gap V B := by
  have h := Sb.boxPlus_pull A.proj B.proj ⊥ ⊥
  simp only [Mor.pull_bot, Sb.ker_proj] at h
  rw [← h, ← Mor.gap_gc, Sb.push_tensor, show (⊥ : Sb A.quot).boxPlus (⊥ : Sb B.quot) = ⊥ by
    simp [Sb.boxPlus], last, Sb.rk_tensor, ← last, ← last (B.proj.push V),
    Mor.gap_gc, Mor.gap_gc, Mor.pull_bot, Mor.pull_bot, Sb.ker_proj, Sb.ker_proj]

private lemma diff {L : Type*} [Lattice L] [Ranked L] {D U U' B : L}
    (h : D ⊓ U ≤ B) (h₁ : U' ≤ U) (h₂ : U' ≤ B) :
    gap U' D + gap U B ≤ gap U D := by
  have : gap U' D ≤ gap (U ⊓ B) D := gap_mono_left (le_inf h₁ h₂) D
  refine (add_le_add this le_rfl).trans ?_
  rw [gap, inf_right_comm, inf_eq_left.mpr ((inf_comm _ _).trans_le h),
    gap, gap]
  linarith

variable {D : Sb (X ⊗ₒ Y)} (A : ℕ → Sb X) (m : ℕ)

/-- Testing at one row : condition on the fixed second prior. -/
lemma row (V B : Sb Y) (hm : A m = ⊥)
    (ht : ∀ i, D ⊓ (A i).tensor V ≤ (A (i+1)).boxPlus B)
    {i : ℕ} (hi : i ≤ m) (U : Sb X) (hu : U ≤ A i) :
    rk U * gap V B ≤ gap (U.tensor V) D := by
  induction hi using Nat.decreasingInduction generalizing U with
  | self =>
    rw [le_bot_iff.mp (hu.trans_eq hm), Sb.rk_bot, zero_mul]
    exact gap_nonneg ..
  | of_succ i _ ih =>
    let U' := U ⊓ A (i+1)
    have h : gap (U'.tensor V) D + gap (U.tensor V) ((A (i+1)).boxPlus B) ≤ _ :=
      diff ((inf_le_inf le_rfl (Sb.tensor_mono hu le_rfl)).trans (ht i))
        (Sb.tensor_mono inf_le_left le_rfl) (by
          rw [Sb.tensor_eq_inf]
          exact inf_le_left.trans (((tRight Y).sub_mono inf_le_right).trans le_sup_left))
    rw [testBox] at h
    change gap (U'.tensor V) D + (rk U - rk U') * _ ≤ _ at h
    linarith only [h, ih U' inf_le_right]

theorem grid (B : ℕ → Sb Y) (n : ℕ) (hm : A m = ⊥) (hn : B n = ⊥)
    (ht : ∀ i j, D ⊓ (A i).tensor (B j) ≤ (A (i+1)).boxPlus (B (j+1)))
    {U : Sb X} (hu : U ≤ A 0) {V : Sb Y} (hv : V ≤ B 0) :
    rk U * rk V ≤ n * gap (U.tensor V) D := by
  suffices ∀ j, j ≤ n → ∀ V ≤ B j, rk U * rk V ≤ ((n:ℝ) - j) * gap (U.tensor V) D by
    simpa using this 0 (Nat.zero_le _) _ hv
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro V h
    rw [le_bot_iff.mp (h.trans_eq hn), Sb.rk_bot, mul_zero, sub_self, zero_mul]
  | of_succ j hj ih =>
    intro V h
    have hrow := row A m V (B (j+1)) hm (fun i =>
      (inf_le_inf le_rfl (Sb.tensor_mono le_rfl h)).trans (ht i j)) (Nat.zero_le _) U hu
    have hcol : rk U * rk (V ⊓ B (j+1)) ≤ ((n:ℝ) - ↑(j+1)) * gap (U.tensor V) D :=
      (ih _ inf_le_right).trans (mul_le_mul_of_nonneg_left
        (gap_mono_left (Sb.tensor_mono le_rfl inf_le_left) D)
        (sub_nonneg.mpr (by exact_mod_cast (show j+1 ≤ n from hj))))
    push_cast at hcol
    rw [gap] at hrow
    linarith only [hrow, hcol]

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High
