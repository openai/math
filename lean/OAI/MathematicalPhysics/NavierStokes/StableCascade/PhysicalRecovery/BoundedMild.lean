module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecoveryDefinition
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.InitialRegularity
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Blowup

/-! # Testing a smooth bounded mild solution in the physical criterion -/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

open StableCascade

theorem driftRegular {k : ℕ} {ν σ : ℝ} {f : Leb ⊤ R3} {a : R3 → R3}
    (hν : 0 < ν) (hσ : 0 ≤ σ) (ae : a =ᵐ[volume] f)
    (smooth : ContDiff ℝ ∞ a) (bc : BoundedContDiff k a) (sol : Solenoidal a) :
    DriftRegular ν k σ (lifespan ν f) (velocity ν f) (fun _ => 0) where
  pos := lifespan_pos hν _
  reg T _ hT := by
    have life {t : ℝ} (ht : t ≤ T) := (EReal.coe_le_coe_iff.mpr ht).trans_lt hT
    refine ⟨⟨?_, ?_⟩, bc_velocity_initial hν ae bc hT, ?_, ?_, ?_⟩
    · intro t ht
      rcases ht.1.eq_or_lt with rfl | pos
      · rw [velocity_zero hν ae smooth.continuous]
        exact smooth
      · exact slice hν ⟨pos, life ht.2⟩
    · intro s hs t ht lt x
      simp only [add_zero]
      exact balance hν hs.1 lt ⟨hs.1.trans_lt lt, life ht.2⟩
        (velocity_ae_nonneg hν ae smooth.continuous hs.1 (life hs.2)) x
    · exact fun _ _ _ _ => JetBoundAt.zero.weaken hσ
    · intro t ht x
      rcases ht.1.eq_or_lt with rfl | pos
      · rw [velocity_zero hν ae smooth.continuous]
        exact congrFun ((solenoidal_iff_coordDivergence (smooth.of_le (by simp))).mp sol) x
      · exact coordDivergence_velocity hν (sol.congr ae) ⟨pos, life ht.2⟩ _
    · intro t ht x
      simp only [drivenCurlRhs, add_zero]
      exact (curl_pde hν (sol.congr ae) ⟨ht.1, life ht.2⟩ x).hasDerivWithinAt
  extend _ _ _ bd := extend_of_bounded hν fun t ht => bd t (Ioc_subset_Icc_self ht)

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
