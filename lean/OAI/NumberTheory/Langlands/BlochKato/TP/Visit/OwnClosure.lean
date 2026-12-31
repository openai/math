module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Owns.OwnAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Capture
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Unlock
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure

/-!
# Ownership (closure)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit

open Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid] {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}

theorem owns (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (B : Braid D dye) (T : TanShift D.E) :
    Owns B T (rot.radar R S) := by
  let := Epoch.standard
  obtain ⟨U⟩ := pw.zoom T.target
  obtain ⟨I, size⟩ := Own.select
  obtain ⟨bat⟩ := pw.battery (A := W.aura (T.zoom U))
    ⟨ch.fixture, ch.ok⟩ ch.face ch.taxed I
  apply Own.of_recordings bat
  intro d pl
  exact Own.capture size (Gait.gait R) ch sa pl
    (Gait.service pw ch sa pl B T) (Gait.flowing ch sa pl B T U bat)

end Visit
end OAI.NumberTheory.Langlands.BlochKato.TP
