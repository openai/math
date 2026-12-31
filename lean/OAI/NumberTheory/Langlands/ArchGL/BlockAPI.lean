module

public import OAI.NumberTheory.Langlands.ArchGLBasic

/-!
# Results on archimedean blocks

These interfaces are used in temperedness estimates (the L² result)
and for the Steinberg automorphic existence lemma in P8 (the isolation result).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands

/-- A unitary block has a coefficient vector giving L²-isometries
on all dyadic determinant shells. -/
class BlockL2 : Prop where
  shell {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K]
      (b : ArchBlock) (hd : b.degree = absDegree K) (hu : b.Unitary) :
    ∃ ℓ : b.rep K →L[ℂ] ℂ, ∀ (a : ℝ), 0 < a → ∀ v,
      (∫ g in MGL.detNorm ⁻¹' Set.Ico a (2*a),
         ‖ℓ ((b.rep K).ρ g v)‖ ^ 2 ∂(MGL.localHaar b.dim K)) = ‖v‖ ^ 2

/-- Matrices of determinant norm one. -/
abbrev detShell (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    Subgroup (MGL n K) := MGL.detNorm.ker

/-- Isolation of the weight-three discrete series on GL₂(real field),
after fixing positive central character. -/
class Isolate : Prop where
  gap {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      [MeasurableSpace K] [BorelSpace K] (hd : absDegree K = 1)
      (μ : Measure (detShell 2 K)) [μ.IsHaarMeasure] :
    ∃ g h : detShell 2 K → ℂ, Continuous g ∧ HasCompactSupport g ∧
      Continuous h ∧ Integrable h μ ∧
      (∫ t, h t * (∫ x, conj (g x) * g (x*t) ∂μ) ∂μ) ≠ 0 ∧
      ∀ (π : HilbDual (MGL 2 K)), (∀ z, π.central (z ^ 2) = 1) →
      ∀ v w, (∫ t, h t * ⟪w, π.rep.ρ t.val v⟫_ℂ ∂μ) ≠ 0 → π.WeightThree
  twist {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      (π : HilbDual (MGL 2 K)) (h : π.WeightThree)
      (χ : LocalChar K) (hu : χ.IsUnitary) (ht : ∀ z, χ (z ^ 2) = 1) :
    π.detTwist χ hu = π

end OAI.NumberTheory.Langlands.ArchGL
