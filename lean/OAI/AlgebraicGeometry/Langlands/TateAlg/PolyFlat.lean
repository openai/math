module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.AnalyticLocalization

import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Analytic localization on affine space
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

open Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

variable (K A) (σ : Type) [Finite σ]

lemma localization_ofPoly :
    IsAnalyticLocalization ((ofPoly (A := A) (σ := σ)).restrictScalars K) where
  ext := by
    intro X _ _ _ _ _ g g' he
    apply DFunLike.coe_injective
    exact denseRange_ofPoly.equalizer (continuous g) (continuous g') (congrArg DFunLike.coe he)
  lifts := by
    intro X' _ _ _ _ _ Y _ _ _ _ _ i hi g h eq
    let c := IsScalarTower.toAlgHom K A (MvPolynomial σ A)
    let x := fun j => g (MvPolynomial.X j)
    have hx (j) : PowerBounded (x j) := by
      refine (powerBounded_iff K _).mpr fun z => ?_
      obtain ⟨y,rfl⟩ := hi z
      change y ((i.comp g) _) ≤ 1
      rw [eq]
      exact (powerBounded_X j).le (Berk.map h y)
    refine ⟨aeval (g.comp c) x (bound _) hx, ?_⟩
    ext <;> simp [x,c]

include K

lemma flat_ofPoly : (ofPoly (A := A) (σ := σ)).Flat := by
  have := isNoetherianRing K A
  exact (localization_ofPoly K A σ).flat

lemma flat : Module.Flat A (TateAlg σ A) := by
  rw [← RingHom.flat_algebraMap_iff, ← ofPoly.comp_algebraMap]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) (flat_ofPoly K A σ)

end OAI.AlgebraicGeometry.Langlands.TateAlg
