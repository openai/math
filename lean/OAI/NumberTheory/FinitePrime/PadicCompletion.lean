module

public import OAI.NumberTheory.FinitePrime.CompletedValuationRing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import OAI.NumberTheory.Padics.ResidueField

/-!
# Completions isomorphic to a p-adic field

An isomorphism identifying the valuation rings preserves the absolute values.
The order of the residue field determines the normalization on each side. This
applies in particular to Mathlib's identification of the completions of ℚ with ℚₚ.
-/

namespace OAI.NumberTheory.FinitePrime

public section

open NumberField IsLocalRing Rat.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : FinitePrime K)
  {p : ℕ} [Fact p.Prime]

theorem absNorm_eq_of_padicInt_equiv (e : ℤ_[p] ≃+* v.adicCompletionIntegers K) :
    v.asIdeal.absNorm = p :=
  v.card_residueField_completion.symm.trans
    ((Nat.card_congr (ResidueField.mapEquiv e).symm.toEquiv).trans (Padics.card_residueField p))

theorem norm_padic_equiv (s : ℚ_[p] ≃+* v.adicCompletion K)
    (e : ℤ_[p] ≃+* v.adicCompletionIntegers K)
    (h : ∀ x : ℤ_[p], (e x : v.adicCompletion K) = s x)
    (x : ℚ_[p]) : ‖s x‖ = ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have hp' : ‖s (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    have hi : Irreducible (e (p : ℤ_[p])) := (MulEquiv.irreducible_iff e).mpr PadicInt.irreducible_p
    simpa only [h, PadicInt.coe_natCast, Padic.norm_p, v.absNorm_eq_of_padicInt_equiv e] using
      v.norm_of_irreducible _ hi
  let y := (p : ℚ_[p]) ^ x.valuation
  have hy : ‖y‖ = ‖x‖ := by
    rw [norm_zpow, Padic.norm_p, inv_zpow, Padic.norm_eq_zpow_neg_valuation hx, zpow_neg]
  have hu : ‖x / y‖ = 1 := by rw [norm_div, hy, div_self (norm_ne_zero_iff.mpr hx)]
  let u : ℤ_[p] := ⟨x / y, hu.le⟩
  have hu' : IsUnit u := PadicInt.isUnit_iff.mpr hu
  have he := (v.isUnit_iff_norm_eq_one _).mp (hu'.map e)
  have hs : ‖s y‖ = ‖y‖ := by rw [map_zpow₀, norm_zpow, norm_zpow, hp']
  rw [h, show (u : ℚ_[p]) = x / y from rfl, map_div₀, norm_div, hs, hy] at he
  simpa only [one_mul] using (div_eq_iff (norm_ne_zero_iff.mpr hx)).mp he

variable (p : Nat.Primes)

@[simp]
theorem absNorm_primesEquiv_symm :
    (primesEquiv.symm p : FinitePrime ℚ).asIdeal.absNorm = p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact absNorm_eq_of_padicInt_equiv _
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv

/-- The residue characteristic is the ordinary prime. -/
@[simp] theorem residueCharacteristic_primesEquiv_symm :
    residueCharacteristic (primesEquiv.symm p : FinitePrime ℚ) = p := by
  let w : FinitePrime ℚ := primesEquiv.symm p
  have e := (absNorm_primesEquiv_symm p).symm.trans w.absNorm_eq
  have h : p.val ∣ w.residueCharacteristic.val :=
    p.2.dvd_of_dvd_pow (dvd_of_eq e)
  exact Subtype.ext
    ((Nat.dvd_prime w.residueCharacteristic.2).mp h |>.resolve_left p.2.ne_one).symm

variable [Fact p.val.Prime]

@[simp]
theorem norm_adicCompletionEquiv (x : ℚ_[p]) :
    ‖Padic.adicCompletionEquiv (𝓞 ℚ) p x‖ = ‖x‖ :=
  norm_padic_equiv _ (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv
    (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toAlgEquiv.toRingEquiv
    (PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) p) x

/-- The finite place corresponding to a rational prime has the usual p-adic normalization. -/
theorem finitePlace_primesEquiv_symm (x : ℚ) :
    FinitePlace.mk (primesEquiv.symm p) x = ‖(x : ℚ_[p])‖ := by
  rw [← norm_algebraMap_completion, ← norm_adicCompletionEquiv p, map_ratCast, eq_ratCast]

end

end OAI.NumberTheory.FinitePrime
