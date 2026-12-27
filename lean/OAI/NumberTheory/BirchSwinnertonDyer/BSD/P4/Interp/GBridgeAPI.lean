module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Approach

/-!
# Semiabelian bridge existence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Topology
open scoped BSD.Common.Analytic

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

theorem exists_gBridge (G : GS ℚ) [G.IsSplitSemiAV] (δ : G.pts Ω) :
    Nonempty (GBridge G δ) := by
  exact Slicing.Track.fixed δ

theorem exists_gChain_arch (G : GS ℚ) [G.IsSplitSemiAV] (P : G.pts Ω) :
    ∃ L : GLimits, ∀ H : ℝ, ∃ V ∈ 𝓝 (0 : G.LieOver ℂ),
      ∀ (σ : Ω →ₐ[ℚ] ℂ) (v : G.LieOver ℂ), v ∈ V →
      ∀ y : G.pts Ω, (∃ m : ℕ+, (m : ℕ) • y = P) →
        G.mapPts σ y = G.expOver ℂ v →
        ∃ (A : GChain G L y) (z : Fin L.d → G.LieOver ℂ),
          ∑ j, z j = v ∧ A.ArchNear σ z H := by
  exact Slicing.exists_gChain_arch G P

theorem exists_gChain_fin (G : GS ℚ) [G.IsSplitSemiAV]
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [Algebra ℚ K] [IsUltrametricDist K] [IsAlgClosed K] :
    ∃ L : GLimits, ∀ H : ℝ, ∀ U ∈ 𝓝 (0 : G.pts K), ∃ V ∈ 𝓝 (0 : G.pts K),
      ∀ (σ : Ω →ₐ[ℚ] K) (y : G.pts Ω), G.mapPts σ y ∈ V →
        ∃ A : GChain G L y, A.FinNear σ U H := by
  exact Slicing.exists_gChain_fin G K

end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
