module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRWindow

/-! # Varying pulse time interface -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology
open Ink

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

def Spectrum.sample {E : Type} (p : E) (u : ℝ) (z : R.Time) :=
  (p,R.hue ((R.shift u)⁻¹ * z))

def Timing : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E × Hue ι → ℝ} {x}, Cg x t → 0 < t x →
    ∃ W ∈ 𝓝 x, ∀ f, R.Tile f → ∃ U : ℝ, 0 ≤ U ∧
      ∀ p u, ∃ (s : R.Time → ℝ) (g : Age R.G),
        Continuous s ∧ 0 ≤ s ∧ (∀ z, s z ≤ U) ∧
        (∀ z, R.sample p u z ∈ W → s z = t (R.sample p u z)) ∧
        (∀ z, g z = s z * (f.slide u) z) ∧ ‖R.M.vec g‖ ≤ U

end OAI.NumberTheory.Langlands.BlochKato.SR
