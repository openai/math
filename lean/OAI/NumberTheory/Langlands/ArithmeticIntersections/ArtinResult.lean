module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinResultAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RegularWave
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.LFuncPrimes

public section

open NumberField InfinitePlace OAI.NumberTheory.Langlands.NumberField.InfinitePlace MeasureTheory
open scoped ContDiff ComplexConjugate Classical

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable (K : Type) [Field K] [NumberField K]

lemma dedekindData_eq : dedekindData K = (1 : HeckeChar K).euler := by
  apply EulerData.ext
  · funext v; simp [dedekindData, HeckeChar.euler_roots, LocalChar.roots]
  · funext v
    simp [dedekindData, HeckeChar.euler_arch, LocalChar.shifts, LocalChar.shift,
      absDegree_comp, mult]
  · simp [dedekindData, HeckeChar.euler_conductor]

private lemma shifts :
    (dedekindData K).shifts =
      nrRealPlaces K • {0} + nrComplexPlaces K • (0 ::ₘ {1}) := by
  unfold EulerData.shifts
  simp only [dedekindData]
  rw [← Fintype.sum_subtype_add_sum_subtype IsReal]
  have h (v : {v : InfinitePlace K // ¬ v.IsReal}) : ¬ v.val.IsReal := v.property
  simp [Subtype.property,h]

private lemma half {f : ℝ → ℂ} (hs : ∀ x, Real.log 2 ≤ |x| → f x = 0) :
    (dedekindData K).half f =
      -(Real.log |(discr K : ℝ)| : ℂ) / 2 * f 0 + (nrRealPlaces K * archDist 0 f +
        nrComplexPlaces K * (archDist 0 f + archDist 1 f)) := by
  have hp (p) : (dedekindData K).primeTerm f p = 0 := by
    rw [EulerData.primeTerm, hs _ ((log_two_le_primeTimeK p).trans (le_abs_self _)), mul_zero]
  have aux (g : ℂ → ℂ) (m : Multiset ℂ) (n : ℕ) :
      ((n • m).map g).sum = n * (m.map g).sum := by
    induction n with
    | zero => simp
    | succ n ih => simp [add_nsmul,add_mul,ih]
  simp [EulerData.half, hp, shifts, neg_div,aux,
    show (dedekindData K).conductor = |(discr K : ℝ)| from rfl]

lemma dedekindData_short {f : ℝ → ℂ} (hs : ∀ x, Real.log 2 ≤ |x| → f x = 0) :
    let d : ℂ := Module.finrank ℚ K
    let r : ℂ := nrRealPlaces K / d
    d⁻¹ * (dedekindData K).trace f =
      -(Real.log |(discr K : ℝ)| : ℂ) / d * f 0 +
        (1+r)/2 * bothArch 0 f + (1-r)/2 * bothArch 1 f := by
  intro d r
  rw [EulerData.trace, half K hs, half]
  · have hn : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have he : (nrRealPlaces K : ℂ) + 2 * nrComplexPlaces K = d := by
      unfold d
      exact_mod_cast card_add_two_mul_card_eq_rank K
    simp [r, bothArch,map_ofNat]
    field_simp
    rw [← he]
    ring
  · intro x hx; simp [hs (-x) (by simpa)]

variable {K} [IsGalois ℚ K] [ArtinTheory] [FiniteArtinTheory] [ParamFamily.InductionTheory]
  [LocalWeil.IndFiniteAPI] [ArtinComparison]

theorem ArtinResult.of_theories {S h} {W : LieWave Gal(K/ℚ)} (hw : IsLieWave S h W)
    (hm : MatchesFrob K S h) : ArtinResult W where
  explicit := ArtinComparison.spec_char
  character := hw.artin hm
  regular hf hc := by rw [dedekindData_eq]; exact hw.dedekind hm hf hc
  short hf hc hs := by
    rw [hw.dedekind hm hf hc, ← dedekindData_eq]
    exact dedekindData_short K hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections
