module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.HasEnergy.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum

/-!
# Input via spectral samples

Statement of the analytic ingredient. This file depends only
on definitions. No finite-mode frequency information passes through
`Packets` other than the submodule itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open _root_.MeasureTheory

namespace Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Spectral energy on (balanced) profiles of seams. -/
def energy (M : UDual G → Measure ℝ) (p : Seam G) : ℝ :=
  (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.spectralEnergy M (fun z => (p.bal z : ℂ))).toReal

structure Supplies (M : UDual G → Measure ℝ) (P : Packets G) : Prop where
  kernel (p : Seam G) :
    p ∈ P.null ↔ ∀ ρ t, t ∈ (M ρ).support →
      _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample (fun z => (p.bal z : ℂ)) ρ t = 0
  finite (p : Seam G) :
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.spectralEnergy M (fun z => (p.bal z : ℂ)) ≠ ⊤
  hasEnergy : P.HasEnergy (energy M)

universe u

def Theorem : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G},
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectrum S h → ∃ P, Supplies (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeMeasure S h) P

end Spectral
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
