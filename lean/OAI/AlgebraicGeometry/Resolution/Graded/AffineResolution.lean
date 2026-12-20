module

public import OAI.AlgebraicGeometry.Resolution.Graded.Basic
import Mathlib.Algebra.CharP.Algebra
import OAI.AlgebraicGeometry.Resolution.Graded.Center.Resolution
import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic
import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Orbit
import OAI.AlgebraicGeometry.Resolution.Graded.Presentation
import OAI.AlgebraicGeometry.Resolution.Graded.ValuationFamily.ScalarPresentation
import OAI.AlgebraicGeometry.Resolution.Graded.Weight.HahnEmbedding
import OAI.RingTheory.CommonField.Operations


open OAI.RingTheory

universe u
namespace OAI.AlgebraicGeometry.Resolution.Graded

open OAI.RingTheory.CommonField

/-- Every finitely generated multigraded domain over a perfect field of prime
characteristic admits a homogeneous resolving center for a homogeneous boundary
ideal when the algebra is smooth away from the boundary. -/
public theorem affine_resolution (k : Type u) [Field k] [PerfectField k]
    [Fact (ringChar k).Prime] {K : Type u} [Field K] [Algebra k K] {J : Type u} [Fintype J]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    (P : (J → ℕ) → Submodule k K) (a : Submodule k K)
    (hP : IsGrading A P) (ha : FiniteHomogeneousSpan A P a) (ha_ne : a ≠ 0)
    (hsmooth : SmoothOff A a) :
    ∃ I : Submodule k K, FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ Resolves A a I := by
  classical
  -- Replace the multigrading with a real weight.
  obtain ⟨weight, hwt⟩ := Weight.exists_of_multigrading hP
  -- Remove zero entries from the marking.
  obtain ⟨S, hS, haS⟩ := ha
  let m := S.erase 0
  have hm : a = ringSpan A m := by
    simp only [m, haS, ringSpan, Finset.coe_erase, Submodule.span_sdiff_singleton_zero]
  have hne : m.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e =>
    ha_ne (by rw [hm, e, Finset.coe_empty, ringSpan_empty])
  -- Include the marks among algebra generators.
  have hg : ∀ f ∈ m, f ∈ A ∧ f ≠ 0 ∧ weight.Homogeneous f := by
    intro f hf
    obtain ⟨hne', hf'⟩ := Finset.mem_erase.mp hf
    obtain ⟨hfA, hfH⟩ := (hwt f).mp (hS f hf')
    exact ⟨hfA, hne', hfH⟩
  obtain ⟨gen, hmgen, hone, hgen, hadj⟩ := weight.exists_homogeneous_generators m hg
  let s : MarkedAlgebra k K :=
    { A := A
      weight := weight
      generators := gen
      one_mem_generators := hone
      generator_ne_zero := fun hf => (hgen _ hf).1
      generator_homogeneous := fun hf => (hgen _ hf).2
      adjoin_generators := hadj
      mark := m
      mark_subset := hmgen
      mark_nonempty := hne
      smoothOff := hm ▸ hsmooth }
  have : Algebra.EssFiniteType k K := by
    have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors s.A)
    exact Algebra.EssFiniteType.comp k s.A K
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  obtain ⟨v, hv⟩ := s.exists_finite_frame_cover
  obtain ⟨Q, hQ⟩ := v.exists_anchored_presentation hv
  obtain ⟨ample, hb⟩ := Center.AmplePresentation.exists_of_anchored hQ
  obtain ⟨T, hT, hneT, hres⟩ := ample.resolves_boundary hb
  rw [hm]
  exact ⟨ringSpan A T, ⟨T, fun f hf => (hwt f).mpr (hT f hf), rfl⟩, hneT, hres⟩

end OAI.AlgebraicGeometry.Resolution.Graded
