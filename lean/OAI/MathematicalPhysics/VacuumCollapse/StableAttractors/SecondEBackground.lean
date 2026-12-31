module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEModel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings

/-!
# Background data (V E3; Stock)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Background data: geometry plus reduction settings in each cylinder.
Predicates separate. -/
structure Background extends CoreModel where
  par : Cyl.Side → ER.Settings

namespace ER

variable {ι E : Type}

/-- Translate a channel to a new block by time τ. -/
def Channel.delayBy (c : Channel ι E) (τ : ℝ) : Channel ι E :=
  ⟨shift (-τ) c.sensor, shift (-τ) c.act⟩

def tileChannels (cs : List (Channel ι E)) (L : ℝ) (n : ℕ) : List (Channel ι E) :=
  (List.range n).flatMap fun i => cs.map fun c => c.delayBy (i * L)

/-- Tile n repeated blocks of length L (including scale channels). -/
def Settings.tile (s : Settings) (L : ℝ) (n : ℕ) : Settings :=
  { s with
    gauge := tileChannels s.gauge L n
    constraint := tileChannels s.constraint L n
    scale := tileChannels s.scale L n
    cap := tileChannels s.cap L n }

end ER

/-- Repeat background at period nL. -/
def Background.tile (b : Background) (n : ℕ) : Background :=
  { b with L := n * b.L, par := fun s => (b.par s).tile b.L n }

open Cyl

/-- Agreement also post-rim, continuing the outer field from the inner.
This lets high interior regularity imply high closed-rim regularity. -/
def CoreModel.Post (m : CoreModel) : Prop :=
  ∀ x ∈ tube 1.05, 1 ≤ rad x → m.G .outer x = pullMetric (cross .outer) (m.G .inner) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
