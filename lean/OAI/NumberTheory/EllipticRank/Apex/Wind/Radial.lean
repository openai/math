module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Gaussian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set

/-- Density at radius `a` of the Gaussian rescaled by `rootTau/r`
(`r` positive). -/
def radial (n : ℕ) (a r : ℝ) :=
  ENNReal.ofReal ((r / rootTau)^n * fog n (r / rootTau * a))

theorem radial_unit (n : ℕ) :
    ∫⁻ r in Ioi 0, radial n 1 r = ENNReal.ofReal (normalizer n) := by
  simp only [radial, mul_one, fog, normalizer]
  refine (ENNReal.ofReal_toReal ?_).symm
  have := rootTau_pos
  have I : Integrable
      (fun r : ℝ => (r / rootTau)^n *
        (rootTau⁻¹^n * Real.exp (-((r/rootTau)^2/2)))) volume := by
    apply ((integrable_rpow_mul_exp_neg_mul_sq
      (b := (rootTau^2 * 2)⁻¹) (by positivity) (s := n)
      (by linarith [(Nat.cast_nonneg (α := ℝ) n)])).const_mul
      (rootTau⁻¹^n * rootTau⁻¹^n)).congr
    refine .of_forall fun r => ?_
    dsimp only
    rw [Real.rpow_natCast, show -((rootTau^2 * 2)⁻¹) * r^2 = -((r/rootTau)^2/2) by ring]
    ring
  exact I.restrict.lintegral_lt_top.ne

theorem radial_eq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioi 0, radial n a r = ENNReal.ofReal (normalizer n / a^(n+1)) := by
  have e : (fun r : ℝ => a • r) ⁻¹' (Ioi 0) = Ioi 0 := by
    ext; simp [mul_pos_iff_of_pos_left ha]
  have f (r : ℝ) : radial n a r = ENNReal.ofReal ((a ^ n)⁻¹) * radial n 1 (a • r) := by
    rw [radial, radial, mul_one, ← ENNReal.ofReal_mul (by positivity),
      show a • r/rootTau = r/rootTau * a by simp; ring]
    congr 1
    field_simp

    ring
  have meas : Measurable (radial n 1) := by unfold radial; fun_prop
  rw [lintegral_congr f, lintegral_const_mul _ (by fun_prop),
    ← e, ← setLIntegral_map measurableSet_Ioi meas (by fun_prop), Measure.map_addHaar_smul _ ha.ne',
    Measure.restrict_smul, lintegral_smul_measure, radial_unit, Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Lower bound from radial interval [1,2]. -/
theorem normalizer_lower (n : ℕ) : (1/10:ℝ)^(n+1) ≤ normalizer n := by
  rw [← ENNReal.ofReal_le_ofReal_iff (normalizer_nonneg n), ← radial_unit]
  have hr : rootTau ∈ Icc (2:ℝ) 3 :=
    ⟨Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]),
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_le_four]⟩)⟩
  have h := rootTau_pos
  calc
    _ = ∫⁻ _ in Ioc (1:ℝ) 2, ENNReal.ofReal ((1/10:ℝ)^(n+1)) := by
      rw [setLIntegral_const, Real.volume_Ioc]
      norm_num
    _ ≤ ∫⁻ r in Ioc 1 2, radial n 1 r := by
      refine setLIntegral_mono' measurableSet_Ioc fun r h' => ?_
      simp only [radial, fog, mul_one]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have hp : 1/10 ≤ r/rootTau*rootTau⁻¹ := by
        field_simp; nlinarith [h'.1,hr.2]
      have hsq : (r/rootTau)^2 ≤ 1 := by
        field_simp; nlinarith [h'.1, h'.2, hr.1]
      gcongr
      apply le_trans _ (Real.add_one_le_exp _)
      linarith
    _ ≤ _ := lintegral_mono_set fun _ h' => show (0 : ℝ) < _ from zero_lt_one.trans h'.1

end OAI.NumberTheory.EllipticRank.Wind
