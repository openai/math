module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Bits
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Codebook.Bind

/-!
# AV Peel codebook

Supplies the geometric input for peeling on radar assays
given a rotor with exponent one-half at a fixed Lie level.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped Gait.Echo.Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

public theorem Codebook.bits (R : Rates K) [R.Valid] (S : Finset (Place ℚ))
    {rot : Rotor K p J} {ℓ : LieQuotient K}
    (so : rot.Sound) (le : rot.Lesser ℓ) (rate : rot.rate = 1/2)
    {μ : ℝ} (hm : 0 < μ) (hm' : μ ≤ 1) :
    Peel.Bits (rot.radar R S) μ := by
  exact Peel.Codebook.bind (Peel.Codebook.geometry R so le rate) hm hm'

end OAI.NumberTheory.Langlands.BlochKato.TP
