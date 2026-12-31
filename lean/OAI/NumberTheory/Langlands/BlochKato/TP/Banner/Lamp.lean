module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flight.Round
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Slides
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Ticket
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Viaduct

/-!
# Playing a batch of columns: scalar ticket

Apply the digitization law at the lamp. We get a digit in
exactly the space of scalar slides used to play the adiabatic
columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio Gait
open Amp
open Scale
open scoped TargetRingTC

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

variable {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
variable {epochIndex : Unit} [epoch : Epoch epochIndex] {U : Zoom T.target} {I : Batch}

open Flight

-- A rounding of x that also represents the slide t.
def Packed (x : Source (B := B) T U I) (t : B.Slides (T.zoom U) I) : Prop :=
  ∃ r : Mat T U I,
    Rounded B T U I x r ∧ (B.drum (T.zoom U) I).Rep 1
      (row (T.zoom U) I (fun n => (D.piano 0).proj (mg n)) r) t

lemma packing {x : Source (B := B) T U I}
    (hx : input (lamp B T) U I x ∈ U.ice (tray I fun _ => lamp B T) room) :
    ∃ t, Packed x t ∧
      (U.target.h {t} {0} = 0 →
        U.target.h {input (lamp B T) U I x} (U.ice (tray I fun _ => lamp B T) pitch⁻¹) = 0) := by
  have digit := Digit.viaduct T U I (fun _ => D.piano 0) (fun _ => B.alto 0)
    (fun _ => B.sm 0) (B.drum (T.zoom U) I) (fun _ => B.alto_ok _) (fun _ => B.alto_C _)
    (qp_std _) rfl (fun hr _ => (B.oil.deck I).mem_b hr)
  obtain ⟨r,t,rnd,rep,small⟩ := ticket digit hx
  exact ⟨t,⟨r,rnd,rep⟩,small⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
