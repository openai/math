module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Battle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.SpanAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Fight
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-!
# The Battle property for play in a battery
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo
open scoped Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {J : Type}

variable [ContactMarginal K] [PrimeDistribution K] [Fintype J] [DecidableEq J]
    {R : Rates K} [R.Valid]
    {p : ℕ} [Fact p.Prime] {rot : Rotor K p J}
    {A : Aura K} {d : Desk K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}

theorem assemble (span : Echo.SpanAPI) (glyph : Pixel.GlyphAPI K)
    (pl : d.Plays A.D S) (sa : Sailing rot ℓ) (bat : Battery A R ℓ S I) :
    d.Battle I (rot.radar R S) A (bat.fleet.roll rot) := by
  have rate : Rated (rot.radar R S) ℓ :=
    ⟨‹R.Valid›, bat.taxed, glyph.letter sa.sound sa.lesser⟩
  intro x y
  refine fight (M := bat.fleet.roll rot)
    bat.a.era (bat.a.toShines.boarded I.alloySize).X_use pl.toValid ?_
    pl.b.symm pl.b.symm pl.seats.symm (fun _ ok => span rate ok) ?_
  · rw [pl.seats]
    by_contra h
    obtain ⟨_, e, _⟩ := bat.taxed _ h
    cases e
  · rw [pl.seats]
    exact (bat.works.league sa.sound sa.lesser).glides

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie
