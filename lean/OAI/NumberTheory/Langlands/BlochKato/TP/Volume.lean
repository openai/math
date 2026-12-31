module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass

/-! # The positive-band volume law (fixed dimension) -/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP

theorem Band.mass_bound {I : Band} (hi : I.Pos) (d : ℕ) {J : Band} (h : J ≤ I) :
    J.mass d ≤ (I.lo ^ (d + 1))⁻¹ * J.span := by
  rw [mul_comm, span, ← integral_const]
  refine integral_mono ((hi.mono h).continuousOn_inv_pow _) continuousOn_const ?_
  intro r hr
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hi _)
    (pow_le_pow_left₀ I.lo_nonneg (h.1.trans hr.1) _)

namespace Budget

variable {R : Type} [CommRing R] {U : Type} [AddCommGroup U] [Lattice U]
variable (B : Budget R U) (E : Point) [Module E.R R]

/-- Fixed volume formula on positive bands.
As with `Radial`, does **not** include the two measured typeclasses. -/
structure Volume (d : ℕ) (vol : U → ℝ) : Prop where
  nonneg (p : U) : 0 ≤ vol p
  wire_cost {I : Band} (h : I.Pos) (p : U) :
    E.size (B.wire I p) = ENNReal.ofReal (vol p * I.mass d)

namespace Volume

variable {B E} {d : ℕ} {vol : U → ℝ}

theorem wire_finite (v : B.Volume E d vol) {I : Band} (h : I.Pos) (p : U) :
    E.size (B.wire I p) ≠ ⊤ := by
  rw [v.wire_cost h]
  exact ENNReal.ofReal_ne_top

theorem wire_dime (v : B.Volume E d vol) {I : Band} (h : I.Pos) (p : U) :
    E.dime (B.wire I p) = vol p * I.mass d := by
  rw [Point.dime, v.wire_cost h]
  exact ENNReal.toReal_ofReal (mul_nonneg (v.nonneg _) (Band.mass_nonneg h _))

theorem calibrated (v : B.Volume E d vol)
    (homog : ∀ (p : U) (n : ℕ), 0 < n → vol (n • p) = vol p * (n : ℝ) ^ d) :
    B.layer.Calibrated E := by
  intro I h p n hn
  change E.size (B.wire _ _) = E.size (B.wire _ _)
  rw [v.wire_cost (h.stretch n hn), v.wire_cost h, Band.stretch, Band.mass_scale,
    homog _ _ hn, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_pos.mpr hn).ne')]

theorem radial [Module ℝ U] (v : B.Volume E d vol) (hc : B.Closed)
    (homog : ∀ (p : U) (n : ℕ), 0 < n → vol (n • p) = vol p * (n : ℝ) ^ d) :
    B.Radial E where
  closed := hc
  calibrated := v.calibrated homog
  shrink {I} h p := by
    refine ⟨max 1 (vol p * (I.lo ^ (d + 1))⁻¹), lt_max_of_lt_left one_pos, fun J hJ => ?_⟩
    rw [v.wire_dime (h.mono hJ)]
    apply le_trans (mul_le_mul_of_nonneg_left (Band.mass_bound h d hJ) (v.nonneg p))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) J.span_nonneg

end Volume
end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
