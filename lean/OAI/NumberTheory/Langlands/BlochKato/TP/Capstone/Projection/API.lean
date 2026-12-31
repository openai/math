module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Genuine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Ferry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Canvas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Exhibition

/-!
Activation of the projection criterion on a common trial.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

open Studio CMP Crown Palace

def API : Prop :=
  ∀ {epochIndex : Unit} [Epoch epochIndex] [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid] {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q r : ℕ} {mode : I → Mode c J} {z : Zenith R c.χ A e}
    {tr : Routes c S} {a : Axes A.b} {f : Orb z.sound c.q S} {d₀ : Dress e tr}
    {P : Marquetry.Tablet K A.S.E.R} {X : Type} [AddCommGroup X] [Module A.Z.R X]
    {m : Mooring A.Z (Seam K) X},
    Picnic r mode z tr a f d₀ → total mode = 2 * q →
    Mikado.Exhibit z tr a d₀ →
    Marquetry.Canvas A.S p P →
    Ferry a f c.R m →
    Genuine P A.T S c.R.P a.J q r m

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
