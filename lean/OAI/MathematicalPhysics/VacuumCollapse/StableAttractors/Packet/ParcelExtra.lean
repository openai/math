module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Additional packet operations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

open Ep (K H)

/-- Interval with room at inverse cap. -/
structure Thick (I : ℋ (Set ℝ)) (c : ℋ ℝ) : Prop where
  interval : Ev (OrdConnected I)
  wide : ∃ s t : ℋ ℝ, Ev (s ∈ I ∧ t ∈ I) ∧ K.Lo 0 (c * (t - s))

variable [Epoch]

/-- Closed period box (includes both faces). -/
def Net.tile : ℋ (Set (X 3)) :=
  {y | ‖y‖ ≤ Real.pi * Net.rad}

variable [Cur]

/-- Apply spatial cutoff at every time. -/
def Parcel.seal {E : Type} [SMul ℝ E] (p : Parcel) (f : X 4 → E) (x : X 4) : E :=
  p.cut (X.tail x) • f x

namespace Parcel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Radial multiplier on axial frequency. -/
def filterAt (p : Parcel) (m : ℝ → ℝ) (f : X 3 → E) : X 3 → E :=
  Net.synth fun k => m (-Net.eta k 0 / p.tone) • p.hear f k

/-- Cut-off approximate axial primitive of order j. -/
def liftZ (p : Parcel) (j : ℕ) (f : X 3 → E) : X 3 → E :=
  p.sealAt fun y =>
    (Complex.I / (p.tone : ℂ)) ^ j • p.filterAt (radPow (-2 * j)) f y

/-- Lift on each time slice. -/
def liftZT (p : Parcel) (j : ℕ) (f : X 4 → E) (x : X 4) : E :=
  p.liftZ j (fun y => f (X.cons (x 0) y)) (X.tail x)

end Parcel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
