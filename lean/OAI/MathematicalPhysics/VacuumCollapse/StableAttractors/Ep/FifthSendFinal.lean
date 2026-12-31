module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendStyle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.FactoryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreen

/-!
# Final gates of the printing senders

The screen is chosen almost annihilating the printing ray. However it
is strictly positive on all rays of the gate and a relay feeding it,
including relays using the reversed quartet.

No positioning data needed. Angle scales at the print vertex (including
cluster radius) are dominated by a fast subpower through `Ep.fast`.
Thus downstream of tuning we'll have good directions of splitting
relative to this fixed screen.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth
open Fifth.Send

variable [Epoch]

/-- Auxiliary scale for choosing printing modulation directions robustly. -/
def tiltScale : Scale := fast 1000000000

/-- Small screen tilt. -/
def slopeBias : ℋ ℝ := tiltScale.val⁻¹

/-- Screen at each final gate and relay. -/
def finalScreen : ℋ (X 4) := tilt slopeBias

/-- The first row always uses the standard quartet; a second is
available on late sender gates with a drive. -/
def finalLabels : ℋ (Fibre → Addr → Label) :=
  fun i => i.starGate.copies quartet [] slopeBias

/-- Connection for each token. -/
def finalSocket (i : Fibre) (j : Addr) : Socket where
  id := i.root.slot j
  zone := .send i.sender
  strong := false
  price := inputPrice i.sender
  thick := false
  cut := false

/-- Gate at which the printing beam is born. -/
def finalGate : ℋ (Fibre → Gate) := fun i => {
  addr := i.gate
  zone := .send i.sender
  detect := false
  ins := i.starGate.ins
  outs := i.starGate.outs
  consumes j := if j = driveLeaf then driveSock i.spout else finalSocket i j
  emits _ := .print i.sender
  label := finalLabels i
  chirp := i.starGate.chirps (finalLabels i)
    (fun _ => .screen finalScreen (K.val ^ χ))
  tx _ := ⟨Mat.one 3, 0, Mat.one 2⟩
  recipe := i.starGate.recipe
}

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
