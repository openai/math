module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Mist
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedRaw

/-!
# The raw ink fabric
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Specialize the Raw module instance to stationary systems; aid typeclass inference
when the source point family applied to an unknown row cannot yet be unified. -/
instance (priority := low) Raw.stationaryModule
    {E : Point} {P : Packets K} {b : ℕ → ℝ}
    {s : ℕ → ENNReal} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer (fun _ => E) uf.ultra s κ}
    (U : Raw P b T) (n : ℕ) : Module E.R (U.M n) :=
  U.moduleV n

namespace Aura

variable (A : Aura K)

abbrev raw (U : ℕ → Coef) : Raw A.P A.b A.T :=
  A.fixed.raw A.T U

abbrev ink := A.raw dark

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
