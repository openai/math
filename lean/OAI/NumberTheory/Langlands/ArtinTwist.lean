module

public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.Explicit.RecurrenceAPI
public import OAI.NumberTheory.Langlands.EulerAnalytic
public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Measurable
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.AverageParam

/-!
# Twisted Artin explicit data

P1 `uni:hecke`, here conditionally on the Artin completion theory and the
recurrence theorem.
-/

public section

set_option autoImplicit false

open NumberField Filter MeasureTheory
open scoped ContDiff

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands Langlands

open Langlands.WeilDegree Langlands.Explicit

variable {F : Type} [Field F] [NumberField F]
variable (P : Param (AbsGal F)) (χ : HeckeChar F)

/-- P1 `uni:hecke` (when the twisting character is unitary). Includes all the local
factor definitions via `laws`, using upper numbering for the Artin exponent. -/
structure ArtinTwistConclusion : Prop where
  laws : ArtinLaws P χ
  completion :
    (artinEuler P χ).explicit.HasCompletion (artinEuler P χ).L (artinEuler P χ).completed
  shifts (μ) : μ ∈ (artinEuler P χ).explicit.pos + (artinEuler P χ).explicit.neg →
    0 ≤ μ.re
  coeff (m) :
    (artinEuler P χ).explicit.coeff m =
      ∑ r ∈ powersOver F m, r.1.resDeg * (artinInv P χ r.1).char (frob _ ^ r.2.val)
  norm_coeff_le (m) :
    ‖(artinEuler P χ).explicit.coeff m‖ ≤ Module.finrank ℚ F * (P.dim : ℝ)
  compare {E : (ℝ → ℂ) → ℂ} {α : ℝ → ℂ}
      (hs : IsSpectral E)
      (hd : HasDiscrepancy (fun h ↦ (artinEuler P χ).explicit.trace h - E h) α)
      (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    (artinEuler P χ).explicit.trace h = E h

variable [ArtinTheory]

lemma artinEuler_coeff (v : FinPlace F) (j : ℕ+) (φ : LocalWeil v.Comp) (hφ : deg φ = 1) :
    (artinEuler P χ).coeff (v,j) = (artinInv P χ v).char (φ ^ j.val) := by
  rw [EulerData.coeff, (artinLaws P χ).roots v φ hφ]
  exact Param.powerSum_roots ..

lemma artinEuler_explicit_coeff (m) :
    (artinEuler P χ).explicit.coeff m =
      ∑ r ∈ powersOver F m, r.1.resDeg * (artinInv P χ r.1).char (frob _ ^ r.2.val) := by
  change rationalCoeffs _ m = _
  apply Finset.sum_congr rfl
  rintro ⟨v,j⟩ -
  rw [artinEuler_coeff P χ v j _ (deg_frob _)]

lemma norm_artinEuler_explicit_coeff_le (hχ : χ.IsUnitary) (m) :
    ‖(artinEuler P χ).explicit.coeff m‖ ≤ Module.finrank ℚ F * (P.dim : ℝ) := by
  refine norm_rationalCoeffs_le m (by positivity) fun r _ ↦ ?_
  refine (((artinLaws P χ).tempered hχ).norm_coeff_le r).trans ?_
  exact_mod_cast (artinLaws P χ).card_roots_le _

theorem ArtinTheory.artinTwist [Recurrence] (hχ : χ.IsUnitary) :
    ArtinTwistConclusion P χ := by
  have h := artinLaws P χ
  obtain ⟨_,he⟩ := h.hasFE hχ
  have hc := (h.continuation hχ).explicit_hasCompletion he
  refine ⟨h, hc, fun μ ↦ ?_, artinEuler_explicit_coeff P χ,
    norm_artinEuler_explicit_coeff_le P χ hχ,
    fun hs hd ↦ (Recurrence.eq hs hc.isAnalytic hd).1⟩
  simpa [EulerData.explicit] using (h.tempered hχ).shifts_nonneg μ

omit [ArtinTheory] in
lemma Param.char_fixed_inertia {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
    [MeasurableSpace W] [BorelSpace W] (P : Param W) (n : ℤ) :
    (P.fixed (inertia W)).char (frob W ^ n) = ∫ w, P.char w ∂degHaar W n := by
  rw [degHaar, subHaar_eq, Measure.map_map (measurable_const_mul _) measurable_subtype_coe,
    integral_map ((measurable_const_mul _).comp measurable_subtype_coe).aemeasurable
      P.continuous_char.aestronglyMeasurable]
  exact P.char_fixed_eq_integral _ _

omit [ArtinTheory] in
lemma artinInv_char (v : FinPlace F) (n : ℤ) :
    (artinInv P χ v).char (frob _ ^ n) =
      ∫ w : LocalWeil v.Comp, P.char (v.loc.galMap (LocalWeil.toGalois _ w)) *
        χ.localComponent v.toPlace (LocalWeil.classArith _ w) ∂degHaar _ n := by
  simp only [artinInv, Param.char_fixed_inertia, artinLocal_char]

lemma artinEuler_coeff_integral (v : FinPlace F) (j : ℕ+) :
    (artinEuler P χ).coeff (v,j) =
      ∫ w : LocalWeil v.Comp, P.char (v.loc.galMap (LocalWeil.toGalois _ w)) *
        χ.localComponent v.toPlace (LocalWeil.classArith _ w) ∂degHaar _ j.val := by
  rw [artinEuler_coeff P χ v j _ (deg_frob _), ← artinInv_char, zpow_natCast]

end OAI.NumberTheory.Langlands
