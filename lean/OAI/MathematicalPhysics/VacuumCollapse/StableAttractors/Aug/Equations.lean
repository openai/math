module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale

/-!
# Equations and linearizations [V F4–5]

The equations for the lab metric are the original reduced equations.
Slots read the lab metric jets and settings along the ray. Indeed the
settings for them can be taken without feedbacks: we use this with
the feedback actuators supported off the ray.

These equations don't use the message. Message is seen through
**regularity**: one requires (at one time to start) regularity of
the remainder in a cusp expansion. The remainder lives in aligned
coordinates. It is the difference between
* `p.G`: lab components simply composed with the chart, and
* `p.cusp`: function of message, rates, slots and metric values at the ray.

Snapshots `Snap` include a slot value and two functions on space (to be
considered up to equality on a slice). We also use the distribution/Hilbert
space representation of these states, defined in `State`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set
open Source (Config)

variable {c : Config}

namespace Play
variable (p : Play c)

/-- Slot velocity from jets without feedback. -/
def velocity (t : ℝ) := Source.velocity p.par.base p.g p.rates t (p.slots t)

def linVelocity (u : Feed ℝ) (x : Run c ℝ) (t : ℝ) : Source.Slots c :=
  p.lin (fun q => q.velocity t) u x

/-- On a time slab. Regularity is on an ambient neighborhood, as with
`COn` elsewhere. No condition here on the cusp remainder. -/
structure Sol (I : Set ℝ) : Prop where
  reg : p.Reg I c.W p.path
  ok : p.Ok I
  wave : EqOn (p.law.F p.g) p.force (p.lab I)
  slots : ∀ t ∈ I, HasDerivAt p.slots (p.velocity t) t

/-- Periodic solution with extra regularity (still no remainder condition). -/
structure Solves : Prop where
  periodic : p.Periodic
  sol : p.Sol univ
  reg : p.Reg univ (mid c) p.path

/-- Linearization. With `free` true we suppress the variation of
the feedback readings. -/
structure LinWith (free : Bool) (I : Set ℝ) (u : Feed ℝ) (x : Run c ℝ) : Prop where
  reg : p.Reg I c.W x
  wave : EqOn (if free then p.frozen.linF p.g x.g else p.law.linF p.g x.g)
    u.force (p.lab I)
  slots : ∀ t ∈ I, HasDerivAt x.slots (p.linVelocity u x t) t

def LinWithC (free : Bool) (I : Set ℝ) (u : Feed ℂ) (x : Run c ℂ) : Prop :=
  p.LinWith free I u.re x.re ∧ p.LinWith free I u.im x.im

abbrev Lin := p.LinWith false
abbrev Free := p.LinWith true
abbrev LinC := p.LinWithC false
abbrev FreeC := p.LinWithC true

/-- Cusp field, including fixed cutoff, in aligned coordinates. -/
def cusp (x : X 4) :=
  Source.cusp (p.g (p.ray (x 0))) (p.slots (x 0)) p.rates p.L
    (fun _ => p.profile) (x 0) (X.tail x)

/-- Remainder in aligned coordinates. -/
def tail := p.G - p.cusp

def linCusp (u : Feed ℝ) (x : Run c ℝ) (y : X 4) :=
  p.lin (fun q => q.cusp y) u x

def linCuspC (u : Feed ℂ) (x : Run c ℂ) (y : X 4) (i : ER.IdS) : ℂ :=
  ⟨p.linCusp u.re x.re y i, p.linCusp u.im x.im y i⟩

def linTail (u : Feed ℝ) (x : Run c ℝ) := p.linG x - p.linCusp u x
def linTailC (u : Feed ℂ) (x : Run c ℂ) := p.linGC x - p.linCuspC u x

end Play

/-- Augmented state: slots and remainder data. -/
abbrev Snap (c : Config) (E : Type) := Desk c E × (X 3 → Wave.Pair ER.IdS E)

namespace Snap

variable {E F : Type}

abbrev slots (a : Snap c E) := a.1
abbrev pair (a : Snap c E) := a.2

def Agree (d : Set (X 3)) (a b : Snap c E) : Prop :=
  a.slots = b.slots ∧ EqOn a.pair b.pair d

def map (f : E → F) (a : Snap c E) : Snap c F :=
  (Desk.map f a.slots, fun x => (f ∘ (a.pair x).1, f ∘ (a.pair x).2))

abbrev ofReal : Snap c ℝ → Snap c ℂ := map Complex.ofReal
abbrev re : Snap c ℂ → Snap c ℝ := map Complex.re
abbrev im : Snap c ℂ → Snap c ℝ := map Complex.im

/-- State regularity via restriction from the torus. -/
def HasC (d : Set (X 3)) (k : ℕ) (a : Snap c ℂ) : Prop :=
  ∃ w : Wave.State ER.IdS, EqOn a.pair w.value d ∧
    (∀ i, (Torus.tor 3).Has k (w.1 i)) ∧ (∀ i, (Torus.tor 3).Has (k - 1 : ℝ) (w.2 i))

def Has (d : Set (X 3)) (k : ℕ) (a : Snap c ℝ) : Prop := a.ofReal.HasC d k

/-- Snapshot at time t of slots z and remainder r. -/
def fromPair [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → Desk c E) (r : Tensor E) (t : ℝ) : Snap c E :=
  (z t, fun x => (r (X.cons t x), pd 0 r (X.cons t x)))

end Snap

namespace Play

variable (p : Play c)

def snap := Snap.fromPair p.slots p.tail
def linSnap (u : Feed ℝ) (x : Run c ℝ) := Snap.fromPair x.slots (p.linTail u x)
def linSnapC (u : Feed ℂ) (x : Run c ℂ) := Snap.fromPair x.slots (p.linTailC u x)

/-- Regularity of the remainder data on a slice. -/
def HasData (k : ℕ) (t : ℝ) := (p.snap t).Has (p.slice t) k

/-- Stability test: no nonzero solution in the initial-regularity class
with nondecaying Floquet multiplier. Equivalently (under our hypotheses)
the monodromy has spectral radius less than 1. -/
def Stable : Prop :=
  ∀ z : ℂ, 1 ≤ ‖z‖ → ∀ x : Run c ℂ, p.LinC p.block 0 x →
    (p.linSnapC 0 x 0).HasC (p.slice 0) (work c) →
    Snap.Agree (p.slice 0) (p.linSnapC 0 x p.L) (z • p.linSnapC 0 x 0) →
    Snap.Agree (p.slice 0) (p.linSnapC 0 x 0) 0

/-- Control of periodic problem by profile variations (only the multiplier
one is needed here). Any jump in the seam space can be realized by a
linearized solution at fixed rates with profile change. -/
def Controlled : Prop :=
  ∀ b : Snap c ℝ, b.Has (p.slice 0) (work c) →
    ∃ φ : Source.Profile, Source.Valid φ ∧
      let u : Feed ℝ := .ofProfile φ
      ∃ x : Run c ℝ, p.Lin p.block u x ∧
        (p.linSnap u x 0).Has (p.slice 0) (work c) ∧
        Snap.Agree (p.slice 0) (p.linSnap u x 0 - p.linSnap u x p.L) b

end Play

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
