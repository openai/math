module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import OAI.NumberTheory.Langlands.FiniteExpansionBasic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Dimension and transcendence degree

For algebras of finite expansion over a field we express the coheight of a
prime as the transcendence degree of its residue field. We reduce to
coheight of the zero prime in a polynomial ring via Noether normalization.
-/

@[expose] public section

open OAI.NumberTheory.Langlands

open Function
open Order hiding Ideal

variable {R S : Type} [CommRing R] [CommRing S]


variable {k : Type} [Field k]

/-- Noether normalization beyond finite type. -/
lemma OAI.NumberTheory.Langlands.Algebra.FiniteExpansion.normalization [Algebra k R] [Nontrivial R]
    (h : FiniteExpansion k R) :
    ∃ n, ∃ f : MvPolynomial (Fin n) k →ₐ[k] R, Injective f ∧ f.toRingHom.IsIntegral := by
  obtain ⟨s, hs, h⟩ := h
  let B := Algebra.adjoin k s
  have : Algebra.FiniteType k B :=
    B.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  obtain ⟨n, f, hf, hfi⟩ := exists_integral_inj_algHom_of_fg k B
  exact ⟨n, B.val.comp f, Subtype.val_injective.comp hf,
    RingHom.IsIntegral.trans f.toRingHom B.val.toRingHom hfi h⟩


namespace OAI.NumberTheory.Langlands.RingHom.IsIntegral
open _root_.RingHom
open scoped _root_.RingHom.IsIntegral

variable {f : R →+* S}

lemma strictMono_comap (hf : f.IsIntegral) : StrictMono (PrimeSpectrum.comap f) := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  intro x y hxy
  exact Ideal.IsIntegral.under_lt_under (R := R)
    (show x.asIdeal < y.asIdeal from hxy)

lemma coheight_comap (hf : f.IsIntegral) (x : PrimeSpectrum S) :
    coheight (PrimeSpectrum.comap f x) = coheight x := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  symm
  refine coheight_eq_of_strictMono _ hf.strictMono_comap ?_ x
  intro x y h
  obtain ⟨I, hx, hI, e⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral y.asIdeal x.asIdeal h.le
  let z : PrimeSpectrum S := ⟨I, hI⟩
  have hz : PrimeSpectrum.comap f z = y := PrimeSpectrum.ext e
  exact ⟨z, lt_of_le_of_ne hx (fun e' => h.ne ((congrArg (PrimeSpectrum.comap f) e').trans hz)),
    hz⟩

lemma ringKrullDim_le (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim R :=
  krullDim_le_of_strictMono _ hf.strictMono_comap

end OAI.NumberTheory.Langlands.RingHom.IsIntegral

lemma OAI.NumberTheory.Langlands.PrimeSpectrum.coe_coheight (x : PrimeSpectrum R) :
    (coheight x : WithBot ℕ∞) = ringKrullDim (R ⧸ x.asIdeal) := by
  let f := Ideal.Quotient.mk x.asIdeal
  have e : PrimeSpectrum.comap f ⊥ = x := PrimeSpectrum.ext (Ideal.mk_ker (I := x.asIdeal))
  have hc : coheight x = coheight (⊥ : PrimeSpectrum (R ⧸ x.asIdeal)) :=
    (congrArg coheight e.symm).trans
      ((RingHom.isIntegral_of_surjective f Ideal.Quotient.mk_surjective).coheight_comap _)
  rw [hc, coheight_bot_eq_krullDim]
  rfl

namespace OAI.NumberTheory.Langlands.Algebra.FiniteExpansion
open _root_.Algebra

variable [Algebra k R]

lemma quotient (h : FiniteExpansion k R) (I : Ideal R) :
    FiniteExpansion k (R ⧸ I) := by
  rw [← RingHom.finiteExpansion_algebraMap, IsScalarTower.algebraMap_eq k R]
  exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).finiteExpansion.comp
    (RingHom.finiteExpansion_algebraMap.mpr h)

lemma ringKrullDim_lt_top (h : FiniteExpansion k R) : ringKrullDim R < ⊤ := by
  cases subsingleton_or_nontrivial R
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  obtain ⟨n, _, _, hf⟩ := h.normalization
  apply hf.ringKrullDim_le.trans_lt
  simp
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top n)

lemma ringKrullDim_eq_trdeg [IsDomain R] (h : FiniteExpansion k R) :
    ringKrullDim R = (Cardinal.toENat (trdeg k R) : WithBot ℕ∞) := by
  obtain ⟨n, f, hf, hfi⟩ := h.normalization
  let A := MvPolynomial (Fin n) k
  have e : PrimeSpectrum.comap f.toRingHom ⊥ = ⊥ :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective f hf)
  have hc : ringKrullDim R = ringKrullDim A := by
    unfold ringKrullDim
    rw [← coheight_bot_eq_krullDim, ← hfi.coheight_comap, e, coheight_bot_eq_krullDim]
  let := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral A R := ⟨hfi⟩
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  rw [hc, ← trdeg_add_eq k A, show trdeg A R = 0 from trdeg_eq_zero]
  simp [A]

lemma coheight_eq_trdeg (h : FiniteExpansion k R) (x : PrimeSpectrum R) :
    coheight x = Cardinal.toENat (trdeg k x.asIdeal.ResidueField) := by
  let A := R ⧸ x.asIdeal
  have : Algebra.IsAlgebraic A x.asIdeal.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  rw [← trdeg_add_eq k A, show trdeg A x.asIdeal.ResidueField = 0 from trdeg_eq_zero,
    add_zero, ← WithBot.coe_eq_coe, x.coe_coheight,
    (h.quotient x.asIdeal).ringKrullDim_eq_trdeg]

end OAI.NumberTheory.Langlands.Algebra.FiniteExpansion
