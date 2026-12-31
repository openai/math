module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Propagation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set
variable [Scale]

open Tests BeaconRegistration HarmonicTransfer
open scoped FastCol

variable [p : Params] [Cuts]

abbrev veilEnd : 𝓡 := 0.30 - (TwoRegionControl.power 206)⁻¹ / 2
abbrev veil := Ioo tb.col veilEnd
abbrev tint := Real.exp (p.B 899.08)
abbrev tintErr := Real.exp (-0.80 * p.B 900)

def Mist (f : Hyper ℝ → AsymptoticVector3) : Prop :=
  ∃ h, RegularOn h veil ∧
    (∀ t ∈ veil, JetBound {v | ‖v‖ ≤ Real.exp (-p.S 204.5)} h t tint) ∧
    ∀ t : Hyper ℝ, t.Moderate → t.col ∈ veil → ‖f t - h t.col‖ ≤ tintErr

theorem Mist.inherit {f g : Hyper ℝ → AsymptoticVector3} (h : Mist g)
    (hc : ∀ t : Hyper ℝ, t.Moderate → t.col ∈ veil → ‖f t - g t‖ ≤ tintErr) : Mist f := by
  obtain ⟨ψ, hr, hj, he⟩ := h
  refine ⟨ψ, hr, hj, fun t ht hu => ?_⟩
  rw [← sub_add_sub_cancel (f t) (g t)]
  have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hc t ht hu) (he t ht hu))

open Cage

/-- Input from III: a late approximation on `veil`. -/
class Misted [Basin] : Prop where
  mist (y) : ‖y‖ = ‖innerRing‖ → Mist (fun t => Basin.wind t.col y)

end StableCascade.ExchangeMoments

namespace StableCascade.BeaconRegistration
open Analysis.AsymptoticField RegularStages SensingAperture
open scoped FastCol

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]

structure LowEcho (s : Stops) (F : Hyper ℝ → AsymptoticVector3)
    (g : 𝓡 → AsymptoticVector3) : Prop where
  reg : Regular g
  jet : ∀ t ∈ buffer s true, JetBound (win s true).dirs g t (Real.exp (p.B 899.08))
  close : ∀ i, ∀ t ∈ Hyper.colRange (buffer s i),
    ‖F t - g t.col‖ ≤ Real.exp (-1.01 * gain i)

variable [Tests.Cuts] [Width] [Activation.Screens] [Epoch]

/-- Receipt for sensing: full-window readings at the chosen epoch. -/
class Outer : Prop where
  echo : ∃ s : Stops, Tests.ti.col - Tests.margin.col ≤ s.strong ∧
    ∀ x : AsymptoticVector3, ‖x‖ = ‖innerRing‖ →
      ∃ g, LowEcho s (fun t =>
        SolX.evalLift (SmTime.trace Epoch.film.main.val t) x) g

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
