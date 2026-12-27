module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Loud

/-!
# Slots in one box

In addition to the formalism for echoed profiles, for echoed profiles
in one box (`Spoken`) we have sharpness and literal quotients.
Moreover, each individual box in a single color gives such
a profile of controlled cost and realizes evaluation on reduction
at active widths, even before proving that its kernel cost
is *exactly* affine above mass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H
variable {A : Arith}

variable [Shifts A]

-- uniform hypotheses
theorem spoken_pulse [H.Good A] (T : Tape A) [T.Good]
    (B : FreqBox) (F : Level) (g : F.G) :
    T.Spoken (B.pulse F g) := by
  simpa only [FreqBox.chorus_single] using T.spoken_chorus B (.single F g)

variable [H.Good A] (T : Tape A) [T.Good] {w v : ℝ}

theorem deg_slot_pulse_le (B : FreqBox) (F : Level) (g : F.G) (w) :
    deg (T.slot w (B.pulse F g)) ≤
      (B.pulse F g).nu * (w + T.rates (some F) * B.h * B.len⁻¹) := by
  exact T.degree_slot_single_le B F g w

theorem iso_red_toSlot_pulse (B : FreqBox) (F : Level) (g : F.G)
    {r} (act : B.Active r w) {d : Depth A} {D} (hd : d ≤ A.shiftP r D) :
    IsIso (d.redMap (T.toSlot w (B.pulse F g))) := by
  rw [← FreqBox.chorus_single]; exact T.iso_red_toSlot_chorus B _ act hd

variable {T} {p q : Profile}

namespace Spoken

variable (hp : T.Spoken p)
include hp

theorem slot_degree (w) : deg (T.slot w p) = w * p.nu + T.overtone p := by
  exact hp.sharp.degree w

theorem epi_slotRestrict (hq : T.Echo q) (le : q ≤ᵐ[volume] p) (w) :
    Epi (T.slotRestrict w p q) := by
  exact hp.sharp.epi_slotRestrict hq le w

theorem iso_red_slotRadix (r) (h : w ≤ v)
    {d : Depth A} (off : ∀ D, d.Coprm (A.shiftP r D)) :
    IsIso (d.redMap (T.slotRadix r w v p)) := by
  exact hp.sharp.iso_red_slotRadix r h off

end Spoken

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
