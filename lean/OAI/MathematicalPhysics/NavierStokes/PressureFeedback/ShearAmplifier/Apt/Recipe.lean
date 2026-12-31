module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Profile
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertionProbe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Line

/-!
# Aperture recipes for the KH slots

Interfaces:
* `Recipe`, `Keeper`: launch ingredients, activation masks,
  focusing data.
* `Antenna`, `Loud`: wave amplitudes for the final slot.
* `Sponsor`, `Sponsored`: actuator specifications.
* `Broadcast`: written kernels, used to play back echoes.

See Paper III §§RK–RH. KH indices 0–14 (actual slots
2–16 via `slot`). The first 14 implement the lens chain
(including positioning kick); the final KH slot houses
the two-edge instability and the probe.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Apt

open Analysis.AsymptoticField Set
open scoped FastCol
open FinalInsertion NonlinearStack

/-- Angle index for each KH slot (first of two for the final slot). -/
def tick (j : Fin 15) : Fin 19 := ⟨j + 3, by omega⟩

lemma slot_tick (i) : Master.slot (tick i) = slot i := by
  simp [tick, Master.slot, slot, Fin.ext_iff]
  omega

lemma slot_strict : StrictMono slot := fun _ _ h => Nat.add_lt_add_right h _

lemma slot_single (j : Fin 14) {k} : Master.slot k = slot j.castSucc ↔ k = tick j.castSucc :=
  (Master.slot_eq_mid (slot_low _) (slot_strict (Fin.castSucc_lt_last _))).trans
    (show k = tick j.castSucc ↔ _ from Fin.ext_iff).symm

variable [Scale]

section

/-- Spatial label and angles. -/
abbrev Position := AsymptoticVector3 × FinalInsertion.Ang

/-- Aperture masks, and all but the final launch voices.
Coordinates in cycles. -/
class Recipe where
  voice : Fin 14 → Position → 𝓡
  lit : Fin 15 → Position → 𝓡
  buffer : Fin 15 → Position → 𝓡
  peak : Position → 𝓡
  axis : Position → 𝓡
  lens : Position → 𝓡
  offset : Position → 𝓡
  pair : Position → 𝓡
  halo : Position → 𝓡
  aura : Position → 𝓡

def changes (j : Fin 15) (a : FinalInsertion.Ang) : Prop :=
  ∀ k, Master.slot k ≠ slot j → a k = 0

variable [Gates]

/-- Some slot variation not off-limits under the gates. -/
def Active (j : Fin 15) (x : Position) : Prop :=
  ∃ a, changes j a ∧ x ∉ Gates.main (slot j) a

/-- Ungated probe shift possible. -/
def Live (x : Position) : Prop :=
  ∃ a, changes 14 a ∧ a 17 = 0 ∧ x ∉ Gates.main 16 a

variable [Room] [Stage] [Params]

/-- Suitable dependence through preceding slots only. -/
structure Before (j : Fin 15) (f : Position → 𝓡) : Prop where
  nice : (flag false).Nice f
  gated : (flag false).Gated f
  early : (flag false).Early (slot j).castSucc f

structure Mask (j : Fin 15) (f : Position → 𝓡) : Prop extends Before j f where
  compact : (flag false).Seal f
  value : ∀ x ∈ (flag false).S, f x ∈ Icc 0 1

def Lease (x y : Position) : Prop := ‖(flag false).cap (y - x)‖ < 1

def Slow (f : Position → 𝓡) (C : ℝ) : Prop :=
  ∀ x ∈ (flag false).S, ∀ y, Lease x y → ‖f y - f x‖ ≤ C / cap 759

open Recipe
variable [Recipe] [Marker]

/-- Dose at a pre-final tick. -/
def dose (j : Fin 14) (x : Position) :=
  -dirDerivWithin univ (Banner.e (tick j.castSucc)) (voice j) x

/-- Dose from final-slot voice. -/
def strengthAt (f : Position → 𝓡) (z : Position) := α₂ * dirDerivWithin univ (Banner.e 17) f z

def focus (x : Position) : Focus :=
  ((Marker.focus (x.1 2), peak x), axis x, lens x)

/-- Nested masks. Any active slot is fully lit; has a port
and some room to spare (`buffer`). For the final slot think,
inside to outside:

* live for probe ⇒ halo full ⇒ aura full;
* pair full: both vorticity jumps fully programmed;
* offset full (even for a partial pair);
* active: can turn off the offset within this;
* light: focusing data OK even at neighbors.

A larger light is required precisely so the geometry of an
active slot is covered by estimates even near mask boundaries. -/
class Keeper : Prop where
  voices (j) : (flag false).Voice (slot j.castSucc) (voice j)
  bound (j) : ∀ x ∈ (flag false).S, ‖voice j x‖ ≤ cap 803
  zero_shift (j) : ∀ x ∈ (flag false).S, x ∈ Gates.main (slot j) 0
  solo : ∀ x ∈ (flag false).S, Active 14 x →
    ∀ a, x ∈ Gates.main 16 a → a 17 = 0
  probe : ∀ x ∈ (flag false).S, Live x →
    ∀ a, x ∈ Gates.main 16 a → a = 0
  lights (j) : Mask j (lit j)
  buffers (j) : Mask j (buffer j)
  lights_active (j) : ∀ x ∈ (flag false).S, Active j x → lit j x = 1
  nested (j) : ∀ x ∈ (flag false).S, lit j x ≠ 0 → buffer j x = 1
  port (j) : ∀ x ∈ (flag false).S, buffer j x ≠ 0 → x.1 ∈ litPort 0.9
  peaks : Before 14 peak ∧ Slow peak (‖B‖ ^ 2)
  axes : Before 14 axis ∧ Slow axis 1
  lenses : Before 14 lens ∧ Slow lens 1
  focus_ok : ∀ x ∈ (flag false).S, lit 14 x ≠ 0 →
    ∀ y, Lease x y → (focus y).OK
  offsets : Mask 14 offset ∧ Slow offset 1
  pairs : Mask 14 pair ∧ Slow pair 1
  halos : Mask 14 halo
  auras : Mask 14 aura
  offset_active : ∀ x ∈ (flag false).S, offset x ≠ 0 → Active 14 x
  offset_full : ∀ x ∈ (flag false).S, pair x ≠ 0 → offset x = 1
  pair_full : ∀ x ∈ (flag false).S, aura x ≠ 0 →
    ∀ y, Lease x y → pair y = 1
  aura_full : ∀ x ∈ (flag false).S, halo x ≠ 0 → aura x = 1
  halo_full : ∀ x ∈ (flag false).S, Live x → halo x = 1

end

/-! ## Wave and actuator specifications -/

open LocalProgram
variable [Params]

/-- Two window amplitudes and the drive input to the actuator. -/
class Antenna where
  plus : Position → 𝓡
  minus : Position → 𝓡
  drive : Ports.Line → Position → 𝓡

/-- Kernel film ingredients at live apertures. -/
class Broadcast where
  duo : Position → SeedResponse.Duo
  film : Position → SeedResponse.Stage

open Relay in
/-- Claimed stress law. -/
class Sponsor where
  native : Ports.Line → StressLaw

variable [Room] [Stage] [Gates]

/-- Ready on the live apertures for both writing and echo replay.
Values elsewhere are zero (in the room; off room we do not care). -/
structure Plays (f : Position → 𝓡) (d : ℝ) : Prop extends Before 14 f where
  bound : ∀ x ∈ (flag false).S, ‖f x‖ ≤ cap 802.5 * d
  live : ∀ x ∈ (flag false).S, f x ≠ 0 → Live x

open Antenna in
/-- Admissibility of the amplitude settings. -/
class Loud [Antenna] : Prop where
  plus : Plays plus 1
  minus : Plays minus 1
  drive {β d} : Play β d → Plays (drive β) d
  drive_add {β γ : Ports.Line} : NearlyInternal β → NearlyInternal γ →
    EqOn (Antenna.drive (β + γ)) (Antenna.drive β + Antenna.drive γ) (flag false).S
  drive_smul (c : 𝓡) {β : Ports.Line} : NearlyInternal β →
    EqOn (Antenna.drive (c • β)) (c • Antenna.drive β) (flag false).S
  drive_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {β : X → Ports.Line} :
    NearlyInternal (Function.uncurry β) →
    NearlyInternalOn (Function.uncurry (Antenna.drive ∘ β)) (univ ×ˢ (flag false).S)

variable [Sponsor]

/-- Panel extends sponsor; unit-letter actuators. -/
class Sponsored [Panelist] : Prop where
  native : Panelist.native = Sponsor.native
  spark {β} : Play β (cap 548) → ∃ m, FinalInsertion.Pulse m ∧
    Panelist.knob β = FinalInsertion.spark m

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
