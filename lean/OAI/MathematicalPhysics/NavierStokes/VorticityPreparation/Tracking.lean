module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import OAI.Analysis.ODE.CompleteFlow.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse

/-! # Paper I, Section 4: tracking by extended harmonic gradients

Interface for the qualitative simultaneous preparation theorem.
-/

open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open scoped ContDiff
open Metric Set

namespace VorticityPreparation

/-- The control space for the qualitative simultaneous preparation theorem. -/
structure IsControlSpace (B Bplus : Set R3) (S : Submodule ℝ (R3 → R3)) : Prop where
  finiteDimensional : FiniteDimensional ℝ S
  dim : Module.finrank ℝ S = 15
  smooth : ∀ u ∈ S, ContDiff ℝ ∞ u
  divg_zero : ∀ u ∈ S, coordDivergence u = 0
  support : ∃ K : Set R3, IsCompact K ∧ K ⊆ Bplus ∧
    ∀ u ∈ S, ∀ x ∉ K, u x = 0
  harmonic : ∀ u ∈ S, ∃ v, IsHarGrad3 v ∧ EqOn u v B

namespace PotentialSynthesis

def CloseC1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (ε : ℝ) (f g : X → X) : Prop :=
  (∀ x, dist (f x) (g x) ≤ ε) ∧
  (∀ x, dist (fderiv ℝ f x) (fderiv ℝ g x) ≤ ε)

/-- A playable path on [a,b] using controls in S as velocities. -/
structure Commanded (S : Submodule ℝ (R3 → R3)) (F : Motion) (a : ℝ := 0) (b : ℝ := 1) :
    Prop extends F.IsMove a b where
  allowed : ∀ t, F.velocity t ∈ S

structure Tracks (S : Submodule ℝ (R3 → R3)) (v : R3 → R3) (ε : ℝ) (F : Motion) :
    Prop extends Commanded S F where
  vanishes : ∃ a : ℝ, 0 < a ∧ ∀ t ∉ Icc a (1 - a), F.velocity t = 0
  endpoint : CloseC1 ε (F 1) (flow (fun _ => v) 0 1)
  endpoint_inv : CloseC1 ε (F.symm 1) (flow (fun _ => v) 1 0)
  path : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, dist (F t x) (flow (fun _ => v) 0 t x) ≤ ε

end PotentialSynthesis
end VorticityPreparation

end

end OAI.MathematicalPhysics.NavierStokes
