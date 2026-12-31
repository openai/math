module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Battle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Assemble
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Studio Scale

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
variable {R : Rates K} [R.Valid] {A : Aura K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J} {d : Desk K}

theorem battle (pl : d.Plays A.D S) (sa : Sailing rot ℓ) {I : Batch}
    (bat : Battery A R ℓ S I) :
    d.Battle I (rot.radar R S) A (bat.fleet.roll rot) := by
  intro x y
  open scoped Echo.Low in
  exact Sortie.assemble Echo.echoAPI.span (Pixel.kit R).glyph pl sa bat

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
