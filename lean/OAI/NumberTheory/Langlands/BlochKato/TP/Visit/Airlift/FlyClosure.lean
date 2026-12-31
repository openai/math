module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.FlyAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.VISAK.Visa

import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Apron
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sunrise
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.FlightProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Codebook.Deliver
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse

/-! Flightpath entry point. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Studio Gait
open scoped Echo.Low

theorem flightpath
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid] {S : Finset (Place ℚ)}
    {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {ℓ : LieQuotient K}
    {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J}
    {B : Braid D dye}
    (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (rate : rot.rate = 1/2) (visa : VISAK D dye B) (T : TanShift D.E) :
    Flightpath B T S (rot.radar R S) := by
  have ok := B.endorsed T ch.equipped ch.ok
  have sky : Skies B T S := {
    ok := ok
    sane := ch.ok
    cut := by
      intro d play x z clips i k le
      exact play.toValid.crop_cut (play.seats.symm ▸ ch.inf_mem)
        play.b.symm ok clips (Nat.cast_nonneg i) (Nat.cast_le.mpr le)
    tame := by
      intro d play x z tame i
      exact play.toValid.crop_tame (play.seats.symm ▸ ch.inf_mem)
        play.b.symm ok (Nat.cast_nonneg i) tame }
  let := Epoch.standard
  obtain ⟨U⟩ := pw.zoom T.target
  have rated := forecast ch sa
  apply from_apron sky U
  · intro d pl
    exact rain B T U _ pw ch sa pl
  · intro μ hm hm'
    exact Codebook.bits R S sa.sound sa.lesser rate hm hm'
  · rintro e ⟨c,h,g⟩
    obtain ⟨_,ev⟩ := Echo.radar_final rated g
    exact ev.mono fun _ => And.left
  · intro _ _ l a
    exact Peel.flight D dye (R := R) ch.equipped.rect ch.ok visa.tec J l a

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
