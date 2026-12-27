module

public import OAI.NumberTheory.FinitePrime.ValuationSubring
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Valuation ring of a finite place

A field element belongs to the local ring exactly when its absolute
value at the corresponding finite place is at most one.
-/

public section

open NumberField WithZero WithZeroMulInt IsDedekindDomain.HeightOneSpectrum

namespace OAI.NumberTheory.FinitePrime

variable {k : Type*} [Field k] [NumberField k] (v : FinitePrime k)

theorem mem_valuationSubringAtPrime_iff_le_one (x : k) :
    x ∈ v.valuationSubringAtPrime k ↔ FinitePlace.mk v x ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, FinitePlace.mk_apply,
    FinitePlace.norm_embedding']
  exact (toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm

theorem valuation_of_ringEquiv {l : Type*} [Field l] [NumberField l] (s : k ≃+* l) (x : k) :
    (equivOfRingEquiv s v).valuation l (s x) = v.valuation k x :=
  OAI.RingTheory.DedekindDomain.valuation_equivOfRingEquiv
    (RingOfIntegers.mapRingEquiv s) v s.toRingHom (RingHom.ext fun _ => rfl) x

theorem finitePlace_apply_ringEquiv {l : Type*} [Field l] [NumberField l]
    (s : k ≃+* l) (x : k) :
    FinitePlace.mk (equivOfRingEquiv s v) (s x) = FinitePlace.mk v x := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.mk_apply,
    FinitePlace.norm_embedding', valuation_of_ringEquiv]
  simp only [absNorm_equivOfRingEquiv]

end OAI.NumberTheory.FinitePrime
