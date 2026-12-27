module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.FiniteTypeZ.Samples
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# The integers as a scheme
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

scoped instance residueField (v : FinitePrime K) : Field (residue v) := Ideal.Quotient.field _

scoped instance finite_residue (v : FinitePrime K) : Finite (residue v) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

theorem card_residue (v : FinitePrime K) : Nat.card (residue v) = q v := rfl

theorem one_lt_q (v : FinitePrime K) : 1 < q v := by
  rw [← card_residue]
  exact Finite.one_lt_card

theorem finite_samples [FiniteTypeZ X] (f : X ⟶ base K) (v : FinitePrime K) :
    Finite (samples f v) :=
  have := FiniteTypeZ.finite X (residue v)
  inferInstance

abbrev zero (K : Type) [Field K] : base K := (⊥ : PrimeSpectrum (𝓞 K))

abbrev point (v : FinitePrime K) : base K :=
  (⟨v.asIdeal, inferInstance⟩ : PrimeSpectrum (𝓞 K))

theorem special_apply (v : FinitePrime K) (x) : special v x = point v := by
  obtain rfl := Subsingleton.elim x (⊥ : PrimeSpectrum (residue v))
  apply PrimeSpectrum.ext
  ext
  exact Ideal.Quotient.eq_zero_iff_mem

theorem point_injective : Function.Injective (point (K := K)) :=
  fun _ _ e => IsDedekindDomain.HeightOneSpectrum.ext
    (congrArg (PrimeSpectrum.asIdeal (R := 𝓞 K)) e)

theorem generic_apply (x) : generic K x = zero K := by
  obtain rfl := Subsingleton.elim x (⊥ : PrimeSpectrum K)
  exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (IsFractionRing.injective (𝓞 K) K))

open PrimeSpectrum in
theorem finite_of_closed {s : Set (base K)} (hs : IsClosed s) (hz : zero K ∉ s) :
    s.Finite := by
  obtain ⟨I, -, rfl⟩ := (isClosed_iff_zeroLocus_radical_ideal (R := 𝓞 K) _).mp hs
  have := Ideal.finiteQuotientOfFreeOfNeBot I (by rintro rfl; exact hz (fun _ => id))
  let f := Ideal.Quotient.mk I
  have e := range_comap_of_surjective _ f Ideal.Quotient.mk_surjective
  rw [show RingHom.ker f = I by simp [f]] at e
  rw [← e]
  exact Set.finite_range _

theorem avoids {s : Set (base K)} (h : s.Finite) :
    ∀ᶠ v : FinitePrime K in cofinite, point v ∉ s :=
  (show {v | point v ∈ s}.Finite from h.preimage point_injective.injOn).compl_mem_cofinite

theorem eventually_special {s : Set (base K)} (hs : IsOpen s) (hz : zero K ∈ s) :
    ∀ᶠ v : FinitePrime K in cofinite, Set.range (special v) ⊆ s := by
  filter_upwards [avoids (finite_of_closed hs.isClosed_compl (not_not.mpr hz))] with v hv
  rintro _ ⟨x, rfl⟩
  rw [special_apply]
  exact of_not_not hv

theorem horizontal_iff (f : X ⟶ base K) (x : X) :
    Horizontal f x ↔ f x = zero K := by
  let ξ : Spec (X.residueField x) := (⊥ : PrimeSpectrum _)
  have e : f x = (X.fromSpecResidueField x ≫ f) ξ := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [e]
  constructor
  · rintro ⟨i, hi⟩
    rw [hi, Scheme.Hom.comp_apply, generic_apply]
  · unfold Horizontal
    obtain ⟨g, hg⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
    rw [← hg]
    intro h
    have hinj : Function.Injective g.hom :=
      (RingHom.injective_iff_ker_eq_bot _).mpr
        (PrimeSpectrum.ext_iff.mp h)
    refine ⟨IsFractionRing.lift hinj, ?_⟩
    rw [generic, ← Spec.map_comp]
    congr 1
    ext a
    exact (IsFractionRing.lift_algebraMap (K := K) hinj a).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff
