module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-! # Probe tolls for the rough chamber

Real estimates including the entry-weight charges (`first`, `higher`). See `Toll/Read.lean` for
the weight ratio on the asymptotic quotient.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ChamberPackets

/-- A system of probe weights for the solve starting at `a`, ending at `b`,
with the regularity and mode charges needed for the high-mode coercivity
argument. -/
structure Toll {p : CostBounds} (c : Camera p) (a b : ℝ) : Prop extends Camera.WeightOK c where
  continuous (i z m) : Continuous (fun t => c.w i t z m)
  slow (i z m) {t s} (h : |t - s| ≤ (p.V ^ 9)⁻¹) :
    |c.w i t z m / c.w i s z m - 1| ≤ (p.V ^ 2)⁻¹
  lower (i t z) (m : ℕ) : p.G ^ (0.45 * Real.sqrt m) ≤ c.w i t z m
  clamp (i t) : c.w i (clip a b t) = c.w i t

namespace Toll

variable {p : CostBounds} [p.Ready] {c : Camera p} {a b : ℝ}

lemma first (h : Toll c a b) (i t z) :
    c.w i t z 1 ≤ p.G ^ (0.456 : ℝ) := by
  apply (h.tariff ..).trans
  apply Real.rpow_le_rpow_of_exponent_le (by spend [])
  rw [Nat.cast_one, Real.sqrt_one]
  have : p.S ^ (-0.075 : ℝ) ≤ 0.001 := by spend []
  linarith

lemma higher (h : Toll c a b) (i t z) {m} (hm : 2 ≤ m) :
    c.w i t z m ≤ (p.G ^ (0.34 : ℝ)) ^ m := by
  apply (h.tariff ..).trans
  rw [← Real.rpow_mul_natCast p.G_pos.le]
  apply Real.rpow_le_rpow_of_exponent_le (by spend [])
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : Real.sqrt m ≤ 0.71 * m := by
    pay [hm', show (1 : ℝ) ≤ 0.71 ^ 2 * 2 by norm_num]
  have hb : p.S ^ (-0.075 : ℝ) * m ≤ 0.001 * m := by spend [hm']
  linarith

end Toll
end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
