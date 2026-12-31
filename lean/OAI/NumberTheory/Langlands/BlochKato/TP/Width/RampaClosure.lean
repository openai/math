module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Width.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Inputs.Conclude
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Width.Sound
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.CascadeClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure

/-! Closure of spectator splitting. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Width

open Gait Studio Concerto

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}

public theorem law (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (B : Braid D dye) (T : TanShift D.E) :
    Law B T S (rot.radar R S) := by
  have svc : ∀ d : Desk K, d.Plays D S → (d.tactus B T (rot.radar R S)).Service :=
    fun _ hd => service pw ch sa hd B T
  refine Inputs.law ⟨?_, B.endorsed T ch.equipped ch.ok, fun p => (svc _ p).toResult⟩
  apply duet W R ℓ rot svc
  intro t ep
  obtain ⟨U⟩ := pw.zoom (epoch := ep) T.target
  obtain ⟨bat⟩ := pw.battery (A := W.aura (T.zoom U))
    ⟨ch.fixture, ch.ok⟩ ch.face ch.taxed theater
  have j {d : Desk K} (hd : d.Plays D S) :=
    (gait R).journey ch sa hd B T U bat
  exact ⟨U, bat, ⟨fun _ hd => (j hd).adjusts, fun hd => (j hd).performs⟩,
    fun d hd => ⟨_, flowing ch sa hd B T U bat, fun _ _ => Iff.rfl⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Width
