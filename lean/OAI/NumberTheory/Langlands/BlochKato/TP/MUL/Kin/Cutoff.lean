module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter

/-!
Separating label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Langlands
open Pixel Real

lemma cutoff {K : Type} [Group K] [TopologicalSpace K]
    (l : LieQuotient K) (a b : ℝ) (h : a < b) :
    ∃ f, Letter l f ∧ (∀ z, z.1.toAdd ≤ a → f z = 1) ∧ (∀ z, b ≤ z.1.toAdd → f z = 0) := by
  have d := sub_pos.mpr h
  let c := (b - a)⁻¹
  have p : 0 < c := inv_pos.mpr d
  refine ⟨fun z => min 1 (max 0 (c * (b - z.1.toAdd))), ⟨1+c,by linarith,?_,?_,?_⟩, ?_, ?_⟩
  · exact continuous_const.min (continuous_const.max
      (continuous_const.mul (continuous_const.sub continuous_fst.toAdd)))
  · intro x
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ min 1 (max 0 _))]
    exact (min_le_left ..).trans (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_exp (by positivity)))
  · intro x y X _
    have lo : c ≤ (1+c) * exp ((1+c) * max |x.1.toAdd| |y.1.toAdd|) :=
      (by linarith : c ≤ 1+c).trans (le_mul_of_one_le_right (by positivity)
        (one_le_exp (by positivity)))
    refine le_trans ?_ (mul_le_mul lo (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)
      (by positivity))
    apply (abs_min_sub_min_le_max ..).trans
    apply max_le
    · rw [sub_self, abs_zero]
      positivity
    apply (abs_max_sub_max_le_max ..).trans
    apply max_le
    · rw [sub_self, abs_zero]
      positivity
    · rw [← mul_sub, abs_mul, abs_of_pos p, sub_sub_sub_cancel_left,
        abs_sub_comm]
  · intro z hz
    exact min_eq_left (le_max_of_le_right
      ((inv_mul_cancel₀ d.ne').ge.trans (mul_le_mul_of_nonneg_left (by linarith) p.le)))
  · intro z hz
    dsimp only
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr hz))]
    exact min_eq_right zero_le_one

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
