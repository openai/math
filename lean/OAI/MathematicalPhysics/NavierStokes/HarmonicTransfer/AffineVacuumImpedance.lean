module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Affine vacuum impedance

Paper II A8.6. At a K-label consider the normalized interior DtN
(multiplied by K/ω²). At effectual axial frequencies `ξ` it agrees to
high accuracy with

    (K ∣ξ∣ − K/2 + τ (K/∣ξ∣)) / ω²,       τ = m²/2 − 1/8.

Here ∣ξ∣ is locally linear, and we can freeze K/∣ξ∣ at 1/∣a∣ within
the required accuracy. This gives our affine replacement `impA`.
Its exact angular dependence matters for dispersion. As a whole it's
near its principal part 1/∣a∣.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Label Classical
open scoped FastCol

variable [Scale] {l : Label} {ξ : 𝓡}

/-- Principal absolute frequency ∣a∣ of a K-label (zero off K). -/
def absFreq (l : Label) : 𝓡 := fixed |a l|

lemma norm_absFreq_le (l : Label) : ‖absFreq l‖ ≤ 1 := norm_fixed_le _

lemma norm_absFreq (hl : l.isK) : ‖absFreq l‖ = 1 :=
  norm_fixed (abs_ne_zero.mpr (fun h => a_eq_zero.mp h hl))

private lemma fixed_abs (a : ℝ) : fixed |a| = |fixed a| := by
  have hm : Monotone (fixed : ℝ → 𝓡) := fun _ _ h => fixed_le.mpr h
  change fixed (max a (-a)) = _
  rw [hm.map_max, fixed_neg]
  rfl

lemma absFreq_eq (l : Label) : absFreq l = |fixed (a l)| := fixed_abs _

lemma close_absFreq (hx : ‖ξ - ω l‖ ≤ ‖D‖) :
    ‖|ξ / K| - absFreq l‖ ≤ ‖D‖ / ‖K‖ := by
  have h : ‖ω l - K * fixed (a l)‖ ≤ ‖D‖ := by
    rw [ω_apply, add_sub_cancel_left]
    trop
  rw [absFreq_eq]
  refine (norm_le_norm_of_abs_le_abs (abs_abs_sub_abs_le_abs_sub ..)).trans ?_
  rw [div_sub' (show K ≠ 0 from (cpowN_pos _).ne'), norm_div]
  exact div_le_div_of_nonneg_right (um_trans hx h) (norm_nonneg _)

namespace Frozen

/-- Principal impedance at a K-label (zero off K). -/
def vacuum (l : Label) : 𝓡 := fixed (|a l|⁻¹)

lemma norm_vacuum_le (l : Label) : ‖vacuum l‖ ≤ 1 := norm_fixed_le _

lemma inv_absFreq (l : Label) : (absFreq l)⁻¹ = vacuum l := (fixed_inv _).symm

lemma norm_vacuum (hl : l.isK) : ‖vacuum l‖ = 1 := by
  rw [← inv_absFreq, norm_inv, norm_absFreq hl, inv_one]

lemma absFreq_ne_zero (hl : l.isK) : absFreq l ≠ 0 :=
  norm_pos_iff.mp ((norm_absFreq hl).symm ▸ zero_lt_one)

lemma absFreq_mul (hl : l.isK) : absFreq l * vacuum l = 1 := by
  rw [← inv_absFreq, mul_inv_cancel₀ (absFreq_ne_zero hl)]

private lemma close_vacuum (hl : l.isK) (hx : ‖ξ - ω l‖ ≤ ‖D‖) :
    ‖vacuum l - K / |ξ|‖ ≤ ‖D‖ / ‖K‖ := by
  have h := close_absFreq hx
  have na := norm_absFreq hl
  have nx := um_eq na (h.trans_lt (by trop))
  have e : |ξ / K|⁻¹ = K / |ξ| := by
    rw [abs_div, abs_of_pos (cpowN_pos _), inv_div]
  have hne := norm_pos_iff.mp (zero_lt_one.trans_eq nx.symm)
  rw [← inv_absFreq, ← e, inv_sub_inv (absFreq_ne_zero hl) hne, norm_div, norm_mul,
    na, nx, one_mul, div_one]
  exact h

/-! ## Affine multiplier -/

def impC (l : Label) : 𝓡 :=
  if l.isK then (((m l : 𝓡) ^ 2 / 2 - 1 / 8) * vacuum l - K / 2) / ω l ^ 2 else 0

def impS (l : Label) : 𝓡 :=
  if l.isK then K / |ω l| / ω l else 0

/-- Affine vacuum impedance at actual frequency ξ. -/
def impA (l : Label) (ξ : 𝓡) := impC l + impS l * ξ

lemma impC_neg (l : Label) : impC (-l) = impC l := by simp [impC, vacuum]

lemma impS_neg (l : Label) : impS (-l) = -impS l := by
  by_cases hl : l.isK <;> simp [impS, hl, div_neg]

lemma impA_neg (l : Label) (ξ : 𝓡) : impA (-l) (-ξ) = impA l ξ := by
  rw [impA, impC_neg, impS_neg, neg_mul_neg, impA]

lemma vacuum_eq {l' : Label} (e : tl l = tl l') : vacuum l = vacuum l' :=
  congrArg (fun i => fixed (|TL.a i|⁻¹)) e

set_option backward.isDefEq.respectTransparency false in
lemma impA_angle {l' : Label} (e : tl l = tl l') (ξ : 𝓡) :
    impA l ξ - impA l' ξ =
      (((m l : 𝓡) ^ 2 - (m l' : 𝓡) ^ 2) / ω l ^ 2) * vacuum l / 2 := by
  have ew : ω l = ω l' := ω_eq.mpr e
  simp only [impA, impC, impS, isK, ← e, ← ew, ← vacuum_eq e]
  split
  · ring
  · rename_i hl
    simp [vacuum, a_eq_zero.mpr (show ¬ l.isK from hl)]

lemma impA_same {l' : Label} (e : tl l = tl l') (hm : |m l| = |m l'|) : impA l = impA l' := by
  funext ξ
  have he : (m l : 𝓡) ^ 2 = (m l' : 𝓡) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← sq_abs, hm, sq_abs]
  rw [← sub_eq_zero, impA_angle e, he, sub_self, zero_div, zero_mul, zero_div]

lemma norm_impS (l : Label) : ‖impS l‖ ≤ ‖K‖⁻¹ := by
  unfold impS
  split
  · rename_i hl
    rw [norm_div, norm_div, norm_abs_eq_norm]
    trop [hl.norm_ω]
  · rw [norm_zero]; positivity

lemma norm_impC (l : Label) : ‖impC l‖ ≤ ‖K‖⁻¹ := by
  unfold impC
  split
  · next hl => trop [norm_vacuum_le l, hl.norm_ω]
  · rw [norm_zero]; positivity

lemma close_impA (hl : l.isK) (hx : ‖ξ - ω l‖ ≤ ‖D‖) :
    ‖impA l ξ - vacuum l‖ ≤ ‖D‖ / ‖K‖ := by
  have h := close_vacuum hl (ξ := ω l) (by rw [sub_self, norm_zero]; exact norm_nonneg _)
  rw [impA, add_sub_assoc]
  refine um_add ((norm_impC l).trans (by trop)) (um_via (impS l * ω l) ?_ ?_)
  · rw [← mul_sub]
    trop [norm_impS l, hx]
  · rw [impS, ite_eq_left hl, div_mul_cancel₀ _ (mt ω_eq_zero.mp hl.not_low)]
    exact um_symm h

private lemma slope_mul (hl : l.isK) (hx : ‖ξ - ω l‖ ≤ ‖D‖) :
    impS l * ξ = K / ω l ^ 2 * |ξ| := by
  have hw : ω l ≠ 0 := mt ω_eq_zero.mp hl.not_low
  have hs : 0 < ξ / ω l := by
    rw [← sub_lt_self_iff (1 : 𝓡)]
    refine col_lt zero_le_one ?_
    rw [norm_sub_rev, div_sub_one hw]
    trop [hx, hl.norm_ω]
  have e : |ξ| = ξ / ω l * |ω l| := by
    rw [← abs_of_pos hs, ← abs_mul, div_mul_cancel₀ _ hw]
  have ha := abs_ne_zero.mpr hw
  rw [e, impS, ite_eq_left hl]
  field_simp
  rw [sq_abs]

/-- Approximation given a three-term DtN estimate for `z` (`Flat.imp_high`). -/
lemma impA_approx (hl : l.isK) (hx : ‖ξ - ω l‖ ≤ ‖D‖)
    {z : 𝓡} (hz : 1 < ‖ξ‖ →
      ‖z - (|ξ| - 1 / 2 + ((m l : 𝓡) ^ 2 / 2 - 1 / 8) / |ξ|)‖ ≤ ‖ξ‖⁻¹ ^ 2) :
    ‖impA l ξ - K / ω l ^ 2 * z‖ ≤ ‖D‖ / ‖K‖ ^ 3 := by
  let τ : 𝓡 := (m l : 𝓡) ^ 2 / 2 - 1 / 8
  let P := |ξ| - 1 / 2 + τ / |ξ|
  refine um_via (K / ω l ^ 2 * P) ?_ ?_
  · have e : impA l ξ - K / ω l ^ 2 * P = τ * (vacuum l - K / |ξ|) / ω l ^ 2 := by
      rw [impA, slope_mul hl hx, impC, ite_eq_left hl]
      unfold P τ
      ring
    rw [e]
    unfold τ
    trop [hl.norm_ω, close_vacuum hl hx]
  · have hn := um_eq hl.norm_ω (hx.trans_lt (by trop))
    have h : ‖z - P‖ ≤ ‖ξ‖⁻¹ ^ 2 := hz (by trop [hn])
    rw [norm_sub_rev, ← mul_sub]
    trop [h, hn, hl.norm_ω]

end Frozen
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
