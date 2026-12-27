module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Right
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Poisson
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API

/-!
# The uniform sum over characters

Poisson identity for the Dedekind Xi. After location and positivity.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl
open NumberField Common ArtinRep MFunc

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem poisson (r : Irr Gal(K/ℚ)) {a : ℝ} (ha : 3/2 ≤ a) (v : ℝ) :
    HasSum (fun u : ℝ => (mult r u : ℝ) * (a / (a^2 + (u-v)^2)))
      (logDeriv (xi r.artin) (center v + a)).re := by
  have hc (s) (h : (xi r.artin).ord s ≠ 0) : s.re = 1/2 := by
    by_cases h' : s ∈ Set.range center
    · obtain ⟨_,rfl⟩ := h'
      simp
    exact (h (by rw [← signedOrder_eq, signedOrder_not_center _ h'])).elim
  simpa only [← signedOrder_eq, signedOrder_center, Int.cast_natCast] using
    (xi_had _).poisson (xi_fe _) hc ha v

theorem mult_summable_poisson (r : Irr Gal(K/ℚ)) {a : ℝ} (ha : 3/2 ≤ a) (v : ℝ) :
    Summable fun u : ℝ => (mult r u : ℝ) * (a / (a^2 + (u-v)^2)) :=
  (poisson r ha v).summable

theorem mult_poisson :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (a : ℝ), 3/2 ≤ a → ∀ v : ℝ,
      (∑ r : Irr Gal(K/ℚ), (r.d : ℝ) * ∑' u : ℝ, (mult r u : ℝ) * (a / (a^2 + (u-v)^2))) ≤
        C * (Real.log |(discr K : ℝ)| + Module.finrank ℚ K * Real.log (2 + a + |v|)) := by
  obtain ⟨C,hC,h⟩ := xi_ld_bound
  refine ⟨C,hC,?_⟩
  intro K _ _ _ a ha v
  -- Count via the completed Dedekind function.
  let A := (triv K).coind ℚ
  have he (s) : (xi A).ord s = ∑ r : Irr Gal(K/ℚ), (r.d : ℤ) * signedOrder r s := by
    simp [A, ord_combo (regular ℚ K), signedOrder_eq]
  have hc (s) (hs : (xi A).ord s ≠ 0) : s.re = 1/2 := by
    by_cases h' : s ∈ Set.range center
    · obtain ⟨_,rfl⟩ := h'
      simp
    simp [he, signedOrder_not_center _ h'] at hs
  have hd := (xi_had A).poisson (xi_fe _) hc ha v
  rw [← hd.unique ((hasSum_sum fun r _ =>
    (mult_summable_poisson r ha v).hasSum.mul_left (r.d : ℝ)).congr_fun (by
      intro u; simp [he, signedOrder_center, Finset.sum_mul, mul_assoc]))]
  apply (Complex.re_le_norm _).trans
  rw [← logConductor_coind_triv, ← show A.dim = Module.finrank ℚ K by simp [A]]
  let z := center v + a
  have hz : z.re = 1/2+a := by simp [z]
  have hi : z.im = v := by simp [z]
  have hr : 2 ≤ z.re := by linarith
  have hi' := Complex.abs_im_le_norm z
  have hu := Complex.norm_le_abs_re_add_abs_im z
  rw [hi] at hi'
  rw [hi, abs_of_pos (by linarith : 0 < z.re)] at hu
  exact h A z hr _ (by linarith [abs_nonneg v]) (by linarith [abs_nonneg v])
    (by linarith [Complex.re_le_norm z])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl
