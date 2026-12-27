module

public import Mathlib
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pos
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.BridgeAI

open OAI.NumberTheory.BirchSwinnertonDyer.BSD
public section

namespace OAI.NumberTheory.EllipticCurve.LSeries

open scoped Real

private theorem conductorFactor_eq {N : ℕ} (hN : 0 < N) (s : ℂ) :
    ((√N / (2 * π) : ℝ) : ℂ) ^ s =
      (N : ℂ) ^ (s / 2) * (2 * (π : ℂ)) ^ (-s) := by
  rw [← Complex.ofReal_natCast, show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by simp]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show 0 < √N / (2 * π) by positivity).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (show 0 < 2 * π by positivity).ne'),
    ← Complex.exp_add, ← Complex.ofReal_log (by positivity),
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity)]
  congr 1
  push_cast
  ring

theorem riemann_hypothesis (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (L Λ : ℂ → ℂ), 0 < N ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      Differentiable ℂ Λ ∧
      (∀ s : ℂ, 0 < s.re →
        Λ s = ((√N / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s) ∧
      (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s) ∧
      ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  let A := Common.Cubic.ec E
  obtain ⟨hd, he, N, w, F, hN, hw, hF, _, hfe, hL⟩ := A.entireL_completed
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have ht : 2 * (π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  let G := fun s : ℂ => (N : ℂ) ^ (s / 2) * F s
  have reflect (s : ℂ) : G (2 - s) = w * G s := by
    dsimp [G]
    rw [hfe (2 - s), sub_sub_cancel, ← mul_assoc, mul_left_comm _ w,
      ← Complex.cpow_add _ _ hn, show (2 - s) / 2 + (1 - (2 - s)) = s / 2 by ring]
    ring
  have right (s : ℂ) (hs : 1 < s.re) : G s ≠ 0 := by
    apply mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))
    intro h
    have hz := A.entireL_ne_zero hs
    rw [hL] at hz
    exact hz (by simp [h])
  refine ⟨N, A.entireL, G, hN, hd, fun s hs => (he s hs).trans
    (Comparator.Elliptic.LSeries_eq E hs).symm, ?_, ?_, ⟨w, hw, reflect⟩, ?_⟩
  · exact (Differentiable.const_cpow (differentiable_id.div_const 2) (Or.inl hn)).mul hF
  · intro s hs
    rw [conductorFactor_eq hN, hL, Complex.cpow_neg]
    have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
    have hp : (2 * (π : ℂ)) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ht)
    dsimp [G]
    field_simp
  · intro s hs
    apply le_antisymm
    · exact le_of_not_gt fun h => right s h hs
    · by_contra! h
      apply right (2 - s) (by simp; linarith)
      rw [reflect, hs, mul_zero]

end OAI.NumberTheory.EllipticCurve.LSeries
