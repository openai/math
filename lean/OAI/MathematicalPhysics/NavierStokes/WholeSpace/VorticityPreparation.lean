module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.PreparationMap
import OAI.Analysis.Fourier.RealSobolev.CoefficientIsometry
import OAI.Analysis.Fourier.WeightedSobolev.Density
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CubicControlSpace
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CoefficientEndpoint
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SimultaneousPreparation

/-!
# Simultaneous preparation of terminal velocities

The control space depends only on the two balls. For a given experiment
the same seed map and imposed motion work for the entire viscosity
interval and for the whole ball of impulses.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open _root_.MeasureTheory Filter Set Metric Analysis.VectorCalculus Analysis.Fourier.RealSobolev
open Analysis.Fourier.WeightedSobolev
open scoped Topology

local notation "L²ᵥ" => Lp R3 2 (volume (α := R3))

/-- Prepare the prescribed Leray-projected impulses to a uniform tolerance
in the Gevrey norm, including derivatives through order J. At ρ = 0
these are the ordinary Hᵐ bounds. -/
theorem prepare_vorticity (x : R3) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ S, IsCubicControlSpace (ball x r) (ball x R) S ∧
      ∀ K U : Set R3, IsCompact K → IsOpen U → K ⊆ U → closure U ⊆ ball x r →
      ∀ (m : ℕ) (ρ σ : ℝ), 3 ≤ m → 0 ≤ ρ → 0 < σ → σ < 1 →
        ∃ Z : Submodule ℝ (L²ᵥ), IsClosed (Z : Set (L²ᵥ)) ∧
          (∀ q, q ∈ Z ↔ ∃ p : R3 → R3, Continuous p ∧ Function.support p ⊆ K ∧
            HasWeightedCoefficients (m + 1) ρ σ p q) ∧
          ∀ (l J : ℕ) (M a b ε d : ℝ), 0 < M → 0 < a → a ≤ b → 0 < ε → 0 < d →
            ∀ᶠ T in 𝓝[>] (0 : ℝ), ∃ h F, IsRetracedFlow S T d h F ∧
              ∃ L : Z →ₗ[ℝ] (R3 → R3), IsLocalizedSeed U l ε L ∧
                ∀ ν ∈ Icc a b, ∃ A, IsPreparationMap m J ρ σ ν T M ε h L A := by
  obtain ⟨S, ctrl, prepare⟩ := VorticityPreparation.simultaneous_preparation x r R hr hR
  have hc := ctrl.isCubicControlSpace
  refine ⟨S, hc, ?_⟩
  intro K U hK hU hKU sub m ρ σ hm hρ hσ high
  let w : Weight := ⟨m, ρ, σ, hρ, hσ, high.le⟩
  obtain ⟨Z, supported, closed, experiments⟩ := prepare K U hK hU hKU sub w hm (Or.inl high)
  obtain ⟨Z', closed', supported', i, hi⟩ := exists_supported_coefficient_space
    (w := w.up 1) (show 2 ≤ m + 1 by omega) closed supported
  refine ⟨Z', closed', supported', fun l J M a b ε d hM ha hab hε hd => ?_⟩
  filter_upwards [experiments l J M a b ε d hM ha hab hε hd, self_mem_nhdsWithin]
    with T exp hT
  obtain ⟨F, e, L, seed, success⟩ := exp
  obtain ⟨P, retrace⟩ := e.exists_retracedFlow hT hd
  obtain ⟨L', localized, eq⟩ := seed.exists_localizedSeed i
  refine ⟨F.velocity, P, retrace, L', localized, ?_⟩
  have motion (t) (_ht : t ∈ Icc 0 T) : ∃ z : Sobolev 2 R3, F.velocity t = z := by
    obtain ⟨D, compact, _, supp⟩ := hc.support
    have test : HartleySpace.Test (F.velocity t) :=
      ⟨hc.smooth _ (e.allowed t), HasCompactSupport.intro' compact compact.isClosed
        (Function.support_subset_iff'.mp (supp _ (e.allowed t)))⟩
    obtain ⟨z, hz⟩ := test.exists_sob 2
    exact ⟨z, hz.symm⟩
  exact fun _ hν => success.exists_preparationMap (le_of_lt hT) motion i hi eq hν

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
