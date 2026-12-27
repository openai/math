module

public import OAI.NumberTheory.FinitePrime.Isomorphism
public import OAI.RingTheory.DedekindDomain.ValuationSubringEquiv
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# The local ring at a finite prime

The residue field of the valuation ring is the quotient of the ring of integers
by the given prime. Its characteristic is the underlying rational prime, and
its cardinality is the absolute norm. Restricting an isomorphism of number
fields identifies the local rings at corresponding primes.
-/

@[expose] public noncomputable section

open NumberField NumberField.RingOfIntegers IsLocalRing

namespace OAI.NumberTheory.FinitePrime

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (s : K ≃+* L) (v : FinitePrime K)

abbrev quotientEquivResidueField :
    𝓞 K ⧸ v.asIdeal ≃+* ResidueField (v.valuationSubringAtPrime K) :=
  IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _

theorem charP_residueField :
    CharP (ResidueField (v.valuationSubringAtPrime K)) v.residueCharacteristic.val where
  cast_eq_zero_iff n := by
    rw [← map_eq_zero v.quotientEquivResidueField.symm, map_natCast,
      ← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact v.natCast_mem_asIdeal_iff n

@[simp]
theorem card_residueField :
    Nat.card (ResidueField (v.valuationSubringAtPrime K)) = v.asIdeal.absNorm :=
  Nat.card_congr v.quotientEquivResidueField.symm.toEquiv

instance finite_residueField : Finite (ResidueField (v.valuationSubringAtPrime K)) :=
  Nat.finite_of_card_ne_zero (v.card_residueField.trans_ne
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne')

/-- Restrict the field isomorphism to the valuation rings at the two primes. -/
abbrev valuationSubringEquiv :
    v.valuationSubringAtPrime K ≃+* (equivOfRingEquiv s v).valuationSubringAtPrime L :=
  OAI.RingTheory.DedekindDomain.valuationSubringEquiv (mapRingEquiv s) v K L

theorem algebraMap_comp_valuationSubringEquiv :
    (algebraMap _ L).comp (valuationSubringEquiv s v).toRingHom =
      s.toRingHom.comp (algebraMap (v.valuationSubringAtPrime K) K) :=
  OAI.RingTheory.DedekindDomain.algebraMap_comp_valuationSubringEquiv (mapRingEquiv s) v
    s.toRingHom (RingHom.ext fun _ => rfl)

end OAI.NumberTheory.FinitePrime
