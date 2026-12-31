module

public import OAI.NumberTheory.Langlands.Witt.BracketTheory
public import OAI.NumberTheory.Langlands.TiltOfCp
import OAI.NumberTheory.Langlands.NormCp
import OAI.NumberTheory.Langlands.WittFrobenius

/-!
# Brackets over Cp
-/

namespace OAI.NumberTheory.Langlands.Ainf

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "J" => Witt.bracket p (Tilt p (Cp p))

public lemma exists_rational_bracket {s : ℝ} {x : AinfC p} (hx : x ∈ J s) (n : ℕ) :
    ∃ q : ℚ, s ≤ q ∧ ∃ y : AinfC p, x - p^n * y ∈ J q := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => ‖x.digit i‖) (by simp)
  obtain ⟨q, hq, hd⟩ : ∃ q : ℚ, s ≤ q ∧ Deep p (x.digit k) q := by
    by_cases h : (x.digit k).val = 0
    · obtain ⟨q, hq⟩ := exists_rat_gt s
      refine ⟨q, hq.le, ?_⟩
      change Deep p (x.digit k).val q
      simp [h]
    obtain ⟨q, hq⟩ := Tilt.exists_depth_rat h
    change Depth p (x.digit k) q at hq
    exact ⟨q, hq.deep_iff.mp (Witt.mem_bracket.mp hx k), hq.deep⟩
  obtain ⟨y, hy⟩ := WittVector.dvd_sub_sum x n
  refine ⟨q, hq, y, ?_⟩
  rw [← hy, sub_sub_cancel]
  apply Submodule.sum_mem
  intro i hi
  apply Ideal.mul_mem_right
  exact Witt.teichmuller_mem_bracket.mpr (hd.of_norm_le (hk i (Finset.range_mono (by omega) hi)))

end OAI.NumberTheory.Langlands.Ainf
