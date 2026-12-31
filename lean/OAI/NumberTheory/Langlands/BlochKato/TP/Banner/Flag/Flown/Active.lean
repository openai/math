module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Lamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Performs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.FlagAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flight.Refrain
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets

/-!
# The active-page comparison

Fix an active axis. If we can read an adiabatic thread value for
a scalar slide (`Read`), and we got the slide by packing an input
(`Packed`), we can compute every fine prefix from the played column.
The alignments ensure we can indeed use the read formula; for this,
the digits of the notes have exactly the required representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open Amp
open Scale
open scoped TargetRingTC

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {W : D.Swivel dye}
variable {R : Rates K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {T : TanShift D.E}
variable {epochIndex : Unit} [epoch : Epoch epochIndex] {U : Zoom T.target} {I : Batch}
  {bat : Battery (W.aura (T.zoom U)) R ℓ S I}

open Flight
namespace Flag.Flown

variable {act : Finset ℕ} {d : Type} {f : Flag D S d}
variable (h : f.Flown B)

local notation "base" => D.baseline S

def flight : Flight B base d := ⟨f.pole,h⟩

private lemma le_flash : topCut ≤ Flash.intReal := by
  rw [flash_eq]
  growth unfold [q] [huge_N]

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {rot : Rotor K p J}

lemma active (valid : (base).Valid)
    (dig : B.Performing T U W R bat.a.toShines) (per : (base).Performs B T U bat rot)
    (r : Echo.Radar K J)
    {x : Source (B := B) T U I}
    (hx : input (lamp B T) U I x ∈ U.ice (tray I fun _ => lamp B T) room)
    {b : Bard K d J} {s} (hs : s ∈ act)
    {t u} (read : f.Read B bat b t s u) (pack : Packed x t)
    {k} (hk : swift k) :
    (base).peek s k u = (base).emit B T U W R I s k (h.flight.readout T act U I r b x s k) ∧
      h.flight.readout T act U I r b x s k ∈ U.ice ((base).rack B T I J s k) room := by
  have tf : Braid.Backdrop T U W I (sheet base s k) ((base).Page I s k) :=
    valid.tableau_Page (A := W.aura (T.zoom U)) I rfl s hk
  obtain ⟨lift,rnd,rep⟩ := pack
  have align := h.flight.represented act (dig tf) hs hk (a := flash) rfl den_flash le_flash hx rnd
  have low := fun l => (align l).1
  refine ⟨?_, h.flight.readout_low T act U I r b low⟩
  let pages := fun i => B.digit T U W R I (sheet base s k) ((base).Page I s k)
    (h.flight.sound T act U I x s k (b.mark i))
  refine (read k hk tf lift pages rep (fun i => (align _).2)).trans ?_
  funext j
  exact (h.flight.readout_emit act (dig tf) per hk r b low j).symm

end Flag.Flown
end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
