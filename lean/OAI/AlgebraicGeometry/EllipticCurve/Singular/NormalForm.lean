module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.Perfect
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Moving a singular point of a Weierstrass cubic to the origin

Over a perfect field, a cubic with zero discriminant admits a change
of Weierstrass coordinates putting the singular point at the
affine origin. In these coordinates its equation has the form
$y^2 + a_1 xy = x^3 + a_2 x^2$.
-/

open WeierstrassCurve

namespace OAI.AlgebraicGeometry.EllipticCurve.Singular

section

variable {R : Type*} [CommRing R]

/-- The origin is on the cubic and both of its partial derivatives vanish there. -/
@[mk_iff]
public structure IsSingularAtOrigin (W : WeierstrassCurve R) : Prop where
  a₃_eq_zero : W.a₃ = 0
  a₄_eq_zero : W.a₄ = 0
  a₆_eq_zero : W.a₆ = 0

public theorem isSingularAtOrigin_iff_not_nonsingular (W : WeierstrassCurve R) :
    IsSingularAtOrigin W ↔ W.toAffine.Equation 0 0 ∧ ¬W.toAffine.Nonsingular 0 0 := by
  simp [isSingularAtOrigin_iff, Affine.equation_iff, Affine.nonsingular_iff]
  tauto

public theorem IsSingularAtOrigin.discriminant_eq_zero {W : WeierstrassCurve R}
    (h : IsSingularAtOrigin W) : W.Δ = 0 := by
  simp [Δ, b₄, b₆, b₈, h.a₃_eq_zero, h.a₄_eq_zero, h.a₆_eq_zero]

end

variable {k : Type*} [Field k]

private theorem of_variableChange (W : WeierstrassCurve k) (hd : W.Δ = 0)
    (c : VariableChange k)
    (h : (c • W).Δ = 0 → ∃ d : VariableChange k, IsSingularAtOrigin (d • (c • W))) :
    ∃ d : VariableChange k, IsSingularAtOrigin (d • W) := by
  obtain ⟨d, hh⟩ := h (by rw [variableChange_Δ, hd, mul_zero])
  exact ⟨d * c, by rwa [mul_smul]⟩

private theorem exists_change_of_charTwoNF [PerfectField k] [CharP k 2]
    (W : WeierstrassCurve k) (h : W.IsCharTwoNF) (hd : W.Δ = 0) :
    ∃ c : VariableChange k, IsSingularAtOrigin (c • W) := by
  cases h with
  | of_j_ne_zero =>
    rw [Δ_of_isCharTwoJNeZeroNF_of_char_two] at hd
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact ⟨W.a₃_of_isCharTwoJNeZeroNF, W.a₄_of_isCharTwoJNeZeroNF, hd⟩
  | of_j_eq_zero =>
    rw [Δ_of_isCharTwoJEqZeroNF_of_char_two] at hd
    have hz : W.a₃ = 0 := by simpa using hd
    obtain ⟨r, hr⟩ := surjective_frobenius k 2 W.a₄
    obtain ⟨t, ht⟩ := surjective_frobenius k 2 W.a₆
    change r ^ 2 = _ at hr
    change t ^ 2 = _ at ht
    refine ⟨⟨1, r, 0, t⟩, ?_⟩
    constructor <;>
      simp [variableChange_def, hz, ← hr, ← ht] <;> grind

private theorem exists_change_of_double_root (W : WeierstrassCurve k) [W.IsShortNF] (r : k)
    (hr : 3 * r ^ 2 = -W.a₄) (he : W.a₆ + r * W.a₄ + r ^ 3 = 0) :
    ∃ c : VariableChange k, IsSingularAtOrigin (c • W) := by
  refine ⟨⟨1, r, 0, 0⟩, ?_⟩
  constructor <;>
    simp [variableChange_def, hr, he]

private theorem exists_change_of_shortNF_of_char_three [PerfectField k] [CharP k 3]
    (W : WeierstrassCurve k) [W.IsShortNF] (hd : W.Δ = 0) :
    ∃ c : VariableChange k, IsSingularAtOrigin (c • W) := by
  rw [Δ_of_isShortNF_of_char_three] at hd
  have hz : W.a₄ = 0 := by simpa using hd
  obtain ⟨r, hr⟩ := surjective_frobenius k 3 (-W.a₆)
  change r ^ 3 = _ at hr
  exact exists_change_of_double_root W r (by grind) (by rw [hz, hr]; ring)

private theorem exists_change_of_charThreeNF [PerfectField k] [CharP k 3]
    (W : WeierstrassCurve k) (h : W.IsCharThreeNF) (hd : W.Δ = 0) :
    ∃ c : VariableChange k, IsSingularAtOrigin (c • W) := by
  cases h with
  | of_j_eq_zero => exact exists_change_of_shortNF_of_char_three W hd
  | of_j_ne_zero =>
    have h1 := W.a₁_of_isCharThreeJNeZeroNF
    have h3 := W.a₃_of_isCharThreeJNeZeroNF
    by_cases he : W.a₂ = 0
    · have : W.IsShortNF := ⟨h1, he, h3⟩
      exact exists_change_of_shortNF_of_char_three W hd
    · rw [Δ_of_isCharThreeJNeZeroNF_of_char_three] at hd
      refine ⟨1, ?_⟩
      rw [one_smul]
      exact ⟨h3, W.a₄_of_isCharThreeJNeZeroNF, by simpa [he] using hd⟩

private theorem exists_change_of_shortNF (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (W : WeierstrassCurve k) [W.IsShortNF] (hd : W.Δ = 0) :
    ∃ c : VariableChange k, IsSingularAtOrigin (c • W) := by
  have h16 : (16 : k) ≠ 0 := by
    rw [show (16 : k) = 2 ^ 4 by ring]
    exact pow_ne_zero _ h2
  rw [Δ_of_isShortNF, mul_eq_zero] at hd
  replace hd := hd.resolve_left (neg_ne_zero.mpr h16)
  by_cases hz : W.a₄ = 0
  · rw [hz, show (27 : k) = 3 ^ 3 by ring] at hd
    have hz' : W.a₆ = 0 := by simpa [h3] using hd
    exact exists_change_of_double_root W 0 (by rw [hz]; ring) (by rw [hz']; ring)
  · let r := -3 * W.a₆ / (2 * W.a₄)
    have hr : 3 * r ^ 2 = - W.a₄ := by
      unfold r
      field_simp
      linear_combination hd
    apply exists_change_of_double_root W r hr
    have hr' : 3 * W.a₆ + r * (2 * W.a₄) = 0 := by
      rw [div_mul_cancel₀ _ (mul_ne_zero h2 hz)]
      ring
    apply (mul_eq_zero.mp (show 3 * (W.a₆ + _ + _) = (0 : k) from ?_)).resolve_left h3
    linear_combination hr' + r * hr

public theorem exists_variableChange_of_discriminant_eq_zero [PerfectField k]
    (W : WeierstrassCurve k) (hd : W.Δ = 0) :
    ∃ c : VariableChange k, IsSingularAtOrigin (c • W) := by
  by_cases h2 : (2 : k) = 0
  · have : CharP k 2 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h2)
    obtain ⟨c, hc⟩ := W.exists_variableChange_isCharTwoNF
    exact of_variableChange W hd c (exists_change_of_charTwoNF _ hc)
  by_cases h3 : (3 : k) = 0
  · have : CharP k 3 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h3)
    obtain ⟨c, hc⟩ := W.exists_variableChange_isCharThreeNF
    exact of_variableChange W hd c (exists_change_of_charThreeNF _ hc)
  let := invertibleOfNonzero h2
  let := invertibleOfNonzero h3
  obtain ⟨c, hc⟩ := W.exists_variableChange_isShortNF
  exact of_variableChange W hd c (exists_change_of_shortNF h2 h3 _)

end OAI.AlgebraicGeometry.EllipticCurve.Singular
