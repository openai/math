module

public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.MVT

/-!
# Difference estimates

Additional `trop` rules estimating differences of expressions. Opt in with
`open scoped AsymptoticField.Tropical.DiffRules`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace Tropical.DiffRules

open Set
open scoped FastCol

section

variable [Scale]

lemma wave_lip (x y : 𝓡) : ‖wave x - wave y‖ ≤ ‖x - y‖ := by
  simpa only [mul_one] using
    (show NearlyInternalOn wave (uIcc y x) from NearlyInternalOn.id.wave).norm_sub_le' (A := 1)
      (fun x _ => (hasDerivAt_wave x).hasDerivWithinAt) (by simp)

lemma exp_one_ok : ExpOK (1 : 𝓡) := by simpa using ExpOK.fixed 1

lemma norm_cexp_le_one {x : 𝓡} (h : x ≤ 1) : ‖cexp x‖ ≤ 1 :=
  (norm_cexp_mono exp_one_ok h).trans (by
    rw [← fixed_one, cexp_fixed, norm_fixed (Real.exp_pos _).ne'])

lemma cexp_lip {x y : 𝓡} (hx : x ≤ 1) (hy : y ≤ 1) :
    ‖cexp x - cexp y‖ ≤ ‖x - y‖ := by
  have l z (h : z ∈ uIcc y x) := h.2.trans (max_le hy hx)
  have k z h := exp_one_ok.mono (l z h)
  simpa only [mul_one] using
    (show NearlyInternalOn cexp (uIcc y x) from NearlyInternalOn.id.cexp k).norm_sub_le' (A := 1)
      (fun z h => (hasDerivAt_cexp (k z h)).hasDerivWithinAt)
      (fun z h => norm_cexp_le_one (l z h))

lemma abs (x y : 𝓡) : ‖|x| - |y|‖ ≤ ‖x - y‖ := norm_abs_sub_abs x y

lemma coe (x y : 𝓡) : ‖(x : 𝓒) - (y : 𝓒)‖ = ‖x - y‖ := by
  rw [← map_sub, norm_algebraMap']

lemma conj (x y : 𝓒) : ‖star x - star y‖ = ‖x - y‖ := by rw [← star_sub, norm_star]

end

variable {K E F : Type} [NormedField K] [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma self (x : E) : ‖x - x‖ = 0 := by simp

lemma neg (x y : E) : ‖-x - -y‖ = ‖x - y‖ := by rw [← neg_sub', norm_neg]

lemma add [IsUltrametricDist E] (x y a b : E) :
    ‖(x + y) - (a + b)‖ ≤ max ‖x - a‖ ‖y - b‖ := by
  rw [add_sub_add_comm]; trop []

lemma sub [IsUltrametricDist E] (x y a b : E) :
    ‖(x - y) - (a - b)‖ ≤ max ‖x - a‖ ‖y - b‖ := by
  rw [sub_sub_sub_comm]; trop []

lemma pair (x y : E) (a b : F) :
    ‖(x, a) - (y, b)‖ = max ‖x - y‖ ‖a - b‖ := rfl

lemma fst (x y : E × F) : ‖x.1 - y.1‖ ≤ ‖x - y‖ := le_max_left _ ‖x.2 - y.2‖

lemma snd (x y : E × F) : ‖x.2 - y.2‖ ≤ ‖x - y‖ := le_max_right ‖x.1 - y.1‖ _

lemma smul [IsUltrametricDist E] [NormedSpace K E] (a b : K) (x y : E) :
    ‖a • x - b • y‖ ≤ max (‖a‖ * ‖x - y‖) (‖a - b‖ * ‖y‖) := by
  rw [show a • x - b • y = a • (x - y) + (a - b) • y by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]]
  trop []

lemma mul [IsUltrametricDist K] (x y a b : K) :
    ‖x * y - a * b‖ ≤ max (‖x‖ * ‖y - b‖) (‖x - a‖ * ‖b‖) :=
  smul x a y b

lemma div (x y a : K) : ‖x / a - y / a‖ = ‖x - y‖ / ‖a‖ := by rw [← sub_div, norm_div]

lemma inv (x y : K) :
    Trop.Trigger ‖x⁻¹ - y⁻¹‖ (‖x⁻¹ - y⁻¹‖ * ‖x‖ * ‖y‖ ≤ ‖x - y‖) := by
  unfold Trop.Trigger
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [← norm_mul, ← norm_mul,
    show (x⁻¹ - y⁻¹) * x * y = y - x by field_simp, norm_sub_rev]

lemma div' [IsUltrametricDist K] (x y a b : K) :
    Trop.Trigger ‖x / a - y / b‖
      (‖x / a - y / b‖ * ‖a‖ * ‖b‖ ≤ max (‖x - y‖ * ‖b‖) (‖y‖ * ‖a - b‖)) := by
  unfold Trop.Trigger
  by_cases ha : a = 0
  · subst a; trop []
  by_cases hb : b = 0
  · subst b; trop []
  rw [← norm_mul, ← norm_mul,
    show (x / a - y / b) * a * b = (x - y) * b - y * (a - b) by field_simp; ring]
  trop []

attribute [scoped trop_rule] self neg add sub mul div abs coe conj wave_lip smul
  pair fst snd inv div'

end Tropical.DiffRules

end

end OAI.Analysis.AsymptoticField
