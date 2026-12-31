module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Concert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.FlagAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Paired
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flag.Flown.Replay
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flight.Performance
import OAI.NumberTheory.Langlands.BlochKato.TP.Meter

/-!
# Playing a yoke

Use the flag theorem. At any epoch and batch, take a zoom of T.target and
replay the played columns there. Crucially it is the *same* flag at all
these epochs, chosen before even knowing what ultrafilter we'll ask for.
Thus we can use the replay test (`SameTune`).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open Scale
open scoped TargetRingTC

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {W : D.Swivel dye}
variable {R : Rates K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {T : TanShift D.E}
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J}
variable {act : Finset ℕ}
  {d : Type} [Fintype d] {χ : Chime K d}
  {H : Type} [Fintype H] {y : H → Bard K d J}

attribute [local instance] ACloud.real

local notation "base" => D.baseline S
local notation "r" => rot.radar R S

theorem play
    (flag : FlagAPI R) (gear : ∀ [Epoch ()], API R)
    (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (rate : rot.rate = 1 / 2)
    (nonempty : act.Nonempty) (active : ∀ x ∈ act, D.b x = 1)
    (spare : ∃ z ∉ act, D.b z = 1)
    (pl : (base).Plays D S)
    (infMem : Place.infinite default ∈ S)
    (song : Song B χ R) (sound : Yoke.Sound y χ rot.U)
    (service : ((base).tactus B T r).Service)
    (flow : ∀ [Epoch ()] (U : Zoom T.target) (I : Batch)
      (bat : Battery (W.aura (T.zoom U)) R ℓ S I),
      ((base).cascade B T U W R r (bat.fleet.roll rot)).Flowing ((base).tactus B T r)) :
    Palace.Played (B.keys.cloud T 0).tame ((base).chord B T r act) y := by
  obtain ⟨z,hz,bz⟩ := spare
  obtain ⟨f,h,benched⟩ := flag B song ch.equipped ch.ok pl.toValid infMem bz
  refine h.flight.played T act r y service ?_ ?_
  · intro tick epoch I
    cases tick
    obtain ⟨U⟩ := pw.zoom T.target
    have lights : (W.aura (T.zoom U)).StageLights R := ⟨ch.fixture,ch.ok⟩
    obtain ⟨bat⟩ := pw.battery lights ch.face ch.taxed I
    refine ⟨U, _, flow U I bat, ?_⟩
    obtain ⟨bench⟩ := benched bat sa rate active hz sound
    exact h.echoes pl.toValid (gear.performing B T U W bat.a.toShines)
      (gear.journey ch sa pl B T U bat).performs bench r nonempty
  · rw [lamp, B.alto_rank T ch.equipped]
    exact ENNReal.ofReal_ne_top

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
