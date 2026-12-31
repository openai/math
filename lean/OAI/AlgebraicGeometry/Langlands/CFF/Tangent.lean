module

public import OAI.AlgebraicGeometry.Langlands.CurveCriteria
public import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.Berk.Connected
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Tangent criterion for a preconnected nontrivial affinoid being a curve -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

open IsLocalRing PrimeSpectrum

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]

theorem tangent_criterion (hc : PreconnectedSpace (Berk A)) (hn : Nontrivial (A →ₐ[K] K))
    (ht : ∀ z : A →ₐ[K] K, ∃ t ∈ RingHom.ker z,
      RingHom.ker z ≤ Ideal.span {t} ⊔ RingHom.ker z ^ 2) :
    Berk.IsCurve A := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (A →ₐ[K] K)
  have : Nontrivial A := x.toRingHom.domain_nontrivial
  have : Nontrivial (PrimeSpectrum A) := by
    refine ⟨⟨⟨_, (pt_ker_isMaximal x).isPrime⟩,
      ⟨_, (pt_ker_isMaximal y).isPrime⟩, fun h => hxy ?_⟩⟩
    exact pt_ker_le (congrArg PrimeSpectrum.asIdeal h).ge
  have := Affinoid.isNoetherianRing K A
  have := Affinoid.isJacobsonRing K A
  have hp (m : Ideal A) (hm : m.IsMaximal) :
      (maximalIdeal (Localization.AtPrime m)).IsPrincipal := by
    obtain ⟨t, tm, te⟩ : ∃ t ∈ m, m ≤ Ideal.span {t} ⊔ m ^ 2 := by
      obtain ⟨z, rfl⟩ := Affinoid.exists_pt_of_maximal K m hm
      exact ht z
    let f := algebraMap A (Localization.AtPrime m)
    have h := Ideal.map_mono (f := f) te
    rw [Ideal.map_sup, Ideal.map_span, image_singleton, Ideal.map_pow, pow_two,
      Localization.AtPrime.map_eq_maximalIdeal] at h
    refine ⟨⟨f t, le_antisymm ?_ ?_⟩⟩
    · exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (by rw [jacobson_eq_maximalIdeal _ bot_ne_top]) h
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ tm)
  have he := (Berk.preconnectedSpace_iff K).mp hc
  refine Berk.IsCurve.of_local ?_ he hp
  intro m hm
  rw [Nat.cast_one]
  apply le_antisymm
  · have := hp m hm
    rw [← IsLocalization.height_map_of_disjoint (S := Localization.AtPrime m)
      m.primeCompl m (disjoint_left.mpr fun _ hx hy => hx hy),
      Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
      (maximalIdeal _) _ ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩
  · by_contra! h
    have h' : m.height = 0 := by simpa using h
    let p : PrimeSpectrum A := ⟨m, hm.isPrime⟩
    have c : IsClopen {p} :=
      ((isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing p).out 2 3).mpr
        (show IsClosed {p} ∧ StableUnderGeneralization {p} from
        ⟨(isClosed_singleton_iff_isMaximal _).mpr hm,
          stableUnderGeneralization_singleton.mpr (Ideal.height_eq_zero_iff.mp h')⟩)
    obtain ⟨e, he', eq⟩ := PrimeSpectrum.isClopen_iff.mp c
    rcases he e he' with rfl|rfl
    · simp at eq
    · simp at eq

end OAI.AlgebraicGeometry.Langlands.CFF
