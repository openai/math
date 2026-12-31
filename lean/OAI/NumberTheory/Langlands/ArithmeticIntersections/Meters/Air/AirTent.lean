module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.Wave.AirCut

/-!
# Manuscript truncation for F reading profiles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set Measurements

variable (r : Range) (σ : Rise) {h : ℝ} (hh : 0 ≤ h)

def tentWave : Wave r where
  h x := h * tent σ r.lo r.hi x
  nonneg x := mul_nonneg hh (tent_nonneg ..)
  vanish x hx := by rw [tent_of_out σ hx,mul_zero]
  lip := by
    refine ⟨⟨h * max 1 σ.val,mul_nonneg hh (le_max_of_le_left zero_le_one)⟩,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hh]
    change _ ≤ h * max 1 σ.val * _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tent_lip_of _ _ _ _ _ (le_max_left ..) (le_max_right ..)) hh

variable {p : ℕ} [Fact p.Prime] {N D : Type} [Nontrivial N] [Finite D]
variable (c : LocalScene p N) (a : Apt N) {y : Measurements.Reading p D}
variable [VerticalSystem] [TestAPI]

lemma truncated (ok : y.Valid) (t) :
    putHeat c a D t r.base ⊔ c.test a t y (fun q => (tentWave r σ hh).cut q.re) =
      putRead c a y σ r.lo r.hi t r.base h :=
  (tentWave r σ hh).cut_test c a ok t

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
