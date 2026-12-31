module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.Statement
import OAI.MathematicalPhysics.NavierStokes.Periodization.Transfer
import OAI.MathematicalPhysics.NavierStokes.Periodization.Launch
import OAI.MathematicalPhysics.NavierStokes.Periodization.SeparatedData
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Solo


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open _root_.MeasureTheory OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel
open OAI.Analysis.Fourier.WeightedSobolev
open StableCascade PhysicalRecovery BoundedMild
open scoped ContDiff FastLp FastSob

/-- The version for arbitrary separated subgroups of translations. -/
theorem transfer : Transfer := launches.transfer

/-- Exact periodization on every sufficiently large cubic torus. -/
theorem blowup_on_large_tori (ν : ℝ) (hν : 0 < ν) :
    ∃ b > 0, ∀ N : ℕ, ∃ a : Sobolev 3 R3, WholeSpaceCenter ν N a ∧
      ∃ R > 0, (∀ x, R < ‖x‖ → a x = 0) ∧ ∃ T₀ > 0, ∀ L : ℝ,
        4 * R ≤ L → BlowupOfPeriodization (cubicLattice L) ν R T₀ b a := by
  obtain ⟨b, pos, h⟩ := transfer ν hν
  refine ⟨b, pos, fun N => ?_⟩
  obtain ⟨a, ha, R, hR, off, T₀, hT, blow⟩ := h N
  refine ⟨a, ha, R, hR, off, T₀, hT, fun L hL => ?_⟩
  exact blow _ ((separated_cubicLattice ((mul_pos (by norm_num) hR).trans_le hL)).mono hL)

end OAI.MathematicalPhysics.NavierStokes.Periodization
