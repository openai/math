module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRosterDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF

/-!
# Nominal packet and slot input for the flight

The nominal construction provides an uncut beam for each packet.
On the flight box this solves the linearized equation and produces
the nominal spark via cutoff, both to good accuracy. `Dock` specifies
these properties. `Known` is also the comparison we ask for at a virtual
secant (see `SealDefs`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open Packet ER Fifth

variable [Epoch]

/-- A small gain unit (ν). -/
@[price_unfold] def nine : ℝ := 0.001 * α * p

section
variable [Cur]

/-- Absolute times for the comparison, including preflight. -/
def seg (b : Birth) : Set ℝ :=
  Set.Icc (b.early - slotLag) (b.slot + 3)

/-- Comoving to Eulerian. -/
def lab (b : Birth) : X 4 → X 4 := chart ∘ b.com

/-- Reference uncut beam in Eulerian coordinates. -/
def baseBeam (i : BID) : CLight :=
  hearth.beam (birth i).center (letter i)

/-- Eulerian linearized equation. -/
def lhs (l : LF) : CLight → CLight :=
  duet ((frozen l).linF (metric l))

/-- Cutoff commutator. -/
def clip (b : Birth) (l : LF) (u : CLight) : CLight :=
  fun x =>
    lhs l (fun y => b.ramp (y 0) • u y) x -
      b.ramp (x 0) • lhs l u x

end

def Within (b : ℋ Birth) (y : ℋ (X 4)) : Prop :=
  Ev (y 0 ∈ seg b) ∧ Ev (X.tail y ∈ b.parcel.box)

/-- Comparison to a proposed slot flash.

`u` is in Eulerian coordinates; `f` argument is comoving. -/
structure Known (b : ℋ Birth) (l : ℋ LF) (u f : ℋ CLight) (r : ℝ) : Prop where
  eqn {y : ℋ (X 4)} : Within b y →
    K.g.Dom (lhs l u (lab b y))
      ((b.d (y 0)) ^ (Source.m rates - 1) * K.val ^ r)
  clip {y : ℋ (X 4)} : Within b y →
    K.g.Dom (Line.clip b l u (lab b y) - f y)
      ((b.d (y 0)) ^ (Source.m rates - 1) * K.val ^ r)

/-- Beam profile bounds through the interval. -/
def OnBoard (b : ℋ Birth) (u : ℋ CLight) (r : ℝ) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ seg b) →
    Roll b.parcel (u ∘ lab b) t fastT
      ((b.d t) ^ Source.m rates * K.val ^ r)

/-- Specification of the nominal input. -/
class Dock : Prop where
  beam {i : ℋ BID} : Born i → OnBoard (birth i) (baseBeam i) nine
  known {i : ℋ BID} : Born i →
    Known (birth i) 0 (baseBeam i) (spark i) (-10 * theta)
  flash {i : ℋ BID} : Born i →
    CPAt (birth i) (Source.m rates - 1) (fun _ => K.val ^ nine) (spark i)
  slot {i : ℋ BID} : Born i →
    Ev (∀ x, spark i x ≠ 0 → x 0 ∈ Set.Icc (birth i).slot ((birth i).slot + 1))
  echo : Ev (∀ i : BID, i.2 ∈ origins → ∀ j x,
    baseBeam (i.shift j) (x + X.cons (mark j) 0) = baseBeam i x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line
