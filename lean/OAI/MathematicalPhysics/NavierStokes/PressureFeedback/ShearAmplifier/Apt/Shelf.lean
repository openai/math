module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.AligningKHSlotsToTraces
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Volley

/-!
# Commissioning single-angle runs

Paper III (KH leading stack into K).
Given the prepared final shear profile, supply
the KH aperture script through the unseeded final slot.
Proof: [Commission](Commission.lean).

* `Shelf`: KH data before choosing an echo seed and a final pivot.
* `Commissioned`: with this shelf the KH part of a K writer meets
  all the single-angle requirements.
  Also the deformation leader and strokes realize the sharp traces
  in the port islands. This provides the leading sharp scenery and
  over it one can construct the resonant pivot.
* `Bound`: after we have the actual writer, record its identification
  with shelf data. (We keep these data separate in the KH construction:
  they are available earlier, and the writer interface in K does
  not mention the shelf.)
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol

section
open FinalInsertion NonlinearStack SymbolAlgebra DifferentialLayer PortEnvironment MovingDomain
open Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix.Norms.Elementwise

/-- Count from the first KH slot (repeat its entry through Q). -/
def sinceQ {n} (i : Fin (n + 1 + 2)) : Fin (n + 1) := ⟨i.val - 2, by omega⟩

variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [InsertionBounds] [Sharp.Screen]
variable [Room] [Stage] [Gates] [Marker] [Recipe]

/-- Final shear. -/
class EdgeProfile where
  voice : Position → 𝓡

variable [EdgeProfile]

def strength := strengthAt EdgeProfile.voice

/-- The input profile as final-slot voice (in dark mode). -/
class Profiled : Prop where
  voice : (flag true).Voice 16 EdgeProfile.voice
  size : ∀ z ∈ (flag true).S, ‖EdgeProfile.voice z‖ ≤ exp (p.B 806)
  budget : Sharp.Budget strength

/-- Script through profile, not yet specifying an echo seed or final pivot. -/
class Shelf where
  cup : Slot 16 → SingleAngleGeometry Room.world
  vowel : Slot 16 → Position → 𝓡
  /-- Deformation through KH slots only (before splicing Q). -/
  lead : Node 16 → DifferentialLayer.Defo Room.world.Sym

variable [Shelf]

namespace Shelf

abbrev bind (b : DifferentialLayer.State Room.world.Sym → LayerSplice.Knob Room.world.Sym)
    (k : LayerSplice.Knob Room.world.Sym) :
    Writer := ⟨cup, vowel, lead, b, k⟩

def m (i) := Room.world.vertical (vowel i)

end Shelf

open Shelf

/-- Writer-ready shelf and identification with sharp traces. -/
class Commissioned : Prop where
  script (i) : 2 ≤ i → ∀ b k, letI := bind b k; Writer.Script i
  finale : vowel 16 = EdgeProfile.voice
  base : lead 2 = root
  rehearsal (i) : Sharp.Placement strength i (cup (slot i)) (m (slot i))
  cost (n : Fin 16) : (stock false).F.B (lead (n.addNat 2)) (p.B 812.1)
  trace (n) : Sharp.Align strength n (lead (n.addNat 2))

class Bound [Writer] : Prop where
  cup : Writer.cup = cup
  vowel : Writer.vowel = vowel
  lead : Writer.lead = lead

end

/-! ## Shelf cups in the chosen flight -/

open FinalInsertion

variable [Scale] [Room] [Shelf] [Writer] [Bound]

lemma bound_m : Writer.m = Shelf.m := by
  funext k
  rw [Writer.m, Bound.vowel]; rfl

variable [Radio] [Chosen]

lemma chosen_slot (i) :
    Chosen.flight.cup (slot i) = Shelf.cup (slot i) ∧
    Chosen.flight.m (slot i) = Shelf.m (slot i) := by
  have hi : ¬ slot i < 2 := not_lt_of_ge (slot_low i)
  simp only [Chosen.flight, flight, ite_eq_right hi, Bound.cup, bound_m, and_self]

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
