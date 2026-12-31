module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APIFly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.SpanAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.EntryFly
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.BattleClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.RampaClosure

/-!
# Closure for Rain
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Studio Scale
open scoped Echo.Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K] {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}
  {d : Desk K}

theorem forecast (ch : Charged R W ℓ S) (sa : Sailing rot ℓ) :
    Echo.Rated (rot.radar R S) ℓ := by
  let := Epoch.standard
  exact ⟨(inferInstance : R.Valid), ch.taxed, (gait R).glyph.letter sa.sound sa.lesser⟩

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

theorem rain
    (B : Braid D dye) (T : TanShift D.E) (U : Zoom T.target) (I : Batch)
    (pw : Powered R) (ch : Charged R W ℓ S)
    (sa : Sailing rot ℓ) (pl : d.Plays D S) :
    d.Rain B T U I (rot.radar R S) := by
  have lit : (W.aura (T.zoom U)).StageLights R := ⟨ch.fixture, ch.ok⟩
  obtain ⟨bat⟩ := pw.battery lit ch.face ch.taxed I
  have ev := (service pw ch sa pl B T).forward (flowing ch sa pl B T U bat)
  intro x y ne
  exact Desk.give_rain Echo.echoAPI (forecast ch sa)
    pl.toValid (pl.seats.symm ▸ ch.inf_mem) pl.b.symm
    (B.endorsed T ch.equipped ch.ok)
    bat ((gait R).performing B T U W _) ev (battle pl sa bat) ne

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
