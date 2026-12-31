module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords

/-!
# Per-birth geometry and timing

Geometry of an individual pulse (birth). Use absolute
times; depth is exponential in time, normalized to 1 at core
(`center`). `com` maps comoving coordinates to aligned (and then a
pose will give Eulerian). `Proper` includes the basic timing condition:
at `early`, longitudinal frequency center is comparable in powers to
`P = K^p`. `slot` is a bit later (by `slotLag`) and `freeze` is later yet
(enough room for strong damping of CP tails, still deep).

See EClip.3, EBirth. See `Roster`
for precise time ranges and estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Ep

/-- Beginning of the slot, relative to early launch. -/
def slotLag [Epoch] : ℋ ℝ := DP * Real.log K.val

/-- Time ramp, applied to time relative to early launch. -/
def slotRamp [Epoch] : ℋ (ℝ → ℝ) := fun t => Real.smoothTransition (t - slotLag)

end Ep

namespace Packet
open Cyl (focus)
open Ep (K rates)

/-- A packet with its assigned times. -/
structure Birth where
  parcel : Parcel
  /-- Reference time of core (depth 1). -/
  center : ℝ
  /-- Early launch time of the assigned slot. -/
  early : ℝ
deriving Inhabited

namespace Birth

variable [Epoch]
variable (b : Birth)

def shift (s : ℝ) : Birth :=
  ⟨b.parcel, b.center + s, b.early + s⟩

/-- Depth. -/
def d (t : ℝ) : ℝ := Wedge.depth rates b.center t

/-- Absolute longitudinal frequency center. -/
def L (t : ℝ) : ℝ := b.parcel.tone / b.d t

/-- Points in aligned chart, from comoving coordinates y. -/
def pos (t : ℝ) (y : X 3) : X 3 :=
  focus + Wedge.dil rates (b.d t) y

/-- Spatial phase covectors in aligned chart, from comoving covectors η. -/
def freq (t : ℝ) (η : X 3) : X 3 :=
  Wedge.dil rates (b.d t)⁻¹ η

/-- Comoving to aligned. -/
def com : X 4 → X 4 := Wedge.com focus rates b.center

/-- Aligned to comoving. -/
def uncom : X 4 → X 4 := Wedge.uncom focus rates b.center

variable [Cur]

/-- Start of slot ramp, when the beam begins to be switched on. -/
def slot : ℝ := b.early + Ep.slotLag

/-- Clipping cutoff in time. -/
def ramp (t : ℝ) : ℝ := Ep.slotRamp (t - b.early)

/-- Time at depth `P^{-a}`. -/
def atDepth (a : ℝ) : ℝ := b.center - a * Ep.p * Real.log K.val / rates.κ

/-- After this time direct response has ended; only outgoing message remains. -/
def freeze : ℝ := b.atDepth 0.65

/-- Envelope extending slot errors with damping. -/
def damp (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (b.slot - t) * w t

end Birth

variable [Epoch]

/-- Comoving fast time derivative cap. -/
def fastT : ℋ ℝ := K.val ^ (3 * Ep.z)

/-- Well-timed, well-shaped birth. -/
structure Proper (b : ℋ Birth) : Prop where
  shape : Shape b.parcel
  freq : Ev (b.L b.early / K.val ^ Ep.p ∈ Set.Icc 1 (Real.exp (rates.κ * Ep.Δ)))

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
