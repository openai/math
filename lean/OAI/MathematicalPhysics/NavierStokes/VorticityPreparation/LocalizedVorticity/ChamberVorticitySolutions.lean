module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.VectorCalculus.DistributionalDivergence

/-! # Chamber vorticity solutions at the continuous level

The solenoidal equation in Paper I is treated classically for smooth inputs.
This file specifies the solution for continuous packet inputs and bounded measurable
environments as well. Use the mild formulation with curl on the *heat* side; thus
no spatial derivative of the vorticity is required.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector FastNormed

/-- A continuous packet with distributional divergence zero. -/
structure WeakPacket (r : ℝ) (f : VF) : Prop where
  cont : Continuous f
  div : Solenoidal f
  supp : Confined r f

namespace Flux

/-- Vorticity `w` evolving in velocity `v`. Used on compact intervals, for positive
period and parabolic viscosities, velocity bounded measurable with continuous
spatial slices. We include integrability explicitly for the pointwise equation. -/
structure Solution (L : ℝ) (ν : ℝ → ℂ) (v w : ℝ → VF) (I : Set ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry w) (I ×ˢ univ)
  per : ∀ t ∈ I, IsPer L (w t)
  div : ∀ t ∈ I, Solenoidal (w t)
  eqn : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ∀ x,
    let flux r := curl (heat (∫ u in r..t, ν u) (fun y => cross (v r y) (w r y))) x
    w t x = heat (∫ r in s..t, ν r) (w s) x + (∫ r in s..t, flux r) ∧
      IntervalIntegrable flux volume s t

/-- Active (feedback to velocity) or passive. -/
inductive Mode
  | active
  | passive

/-- Active velocity includes the BS term plus prescribed velocity.
Passive uses just prescribed velocity. -/
abbrev velocity : Mode → ℝ → (ℝ → VF) → (ℝ → VF) → ℝ → VF
  | .active => induced
  | .passive => fun _ v _ => v

/-- Select a solution on [a,b] with prescribed velocity H (including
any environmental velocity) and starting vorticity f. Definition total;
for a successful evolution one needs existence. -/
def select (m : Mode) (L : ℝ) (ν : ℝ → ℂ) (H : ℝ → VF) (a b : ℝ) (f : VF) : ℝ → VF :=
  Classical.epsilon fun w => Solution L ν (velocity m L H w) w (Icc a b) ∧ w a = f

abbrev evolve := select .active
abbrev travel := select .passive

end Flux
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
