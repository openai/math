module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.Embark
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMOffset

/-!
# The realizability condition on an ideal cargo

This records the steps of passing from an ideal old region, to a chopped one,
to a marked one, a perturbation of that, and a further perturbation.
The number of steps matters because regularity thresholds are pre-budgeted,
and because core or other geometry choices might not be continuously selectable
on open sets.

`Seal` is a slot for additional geometric requirements; these need not appear
in any of the approximation/continuity statements. They are the certification
that each old region really does come with the right slab, the right core realization
and chaos properties, an admissible address and the news marking.

The early news here are left separate from later prescribed pulses.
Through all the steps we have a common bridge, relating the early marking
to the AP chart in the band occupied by the cut.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

structure Booking where
  e : Embark
  x : Notice

/-- Extra requirements as a function of the start, bridge and early material. -/
abbrev Seal := ℝ → Bridge → Booking → Prop

namespace Booking
open SmoothBranching

variable (F : Seal) (k : ℕ) (a : ℝ) (B : Bridge)

structure Valid (b : Booking) (r : ℝ) : Prop where
  cert : F a B b
  good : b.e.Good k a r
  notice : b.x.Good
  anchor {p : Sky} : p.1 ∈ Embark.band a r → p.2 ≠ 0 →
    b.e.S p = B.aimed b.x.σ straight p
  inertial : B.Inertial
  ancient : B.Ancient b.x a b.e.inlet.bill

/-- Can accommodate further news perturbations for the given number of steps.
At each step we allow sequential convergence. -/
def Room : ℕ → Booking → Prop
 | 0, _ => True
 | d+1, b => ∀ s : ℕ → News, Tendsto s atTop newsSmall →
   ∃ r, ∃ u : ℕ → Booking, Embark.Conv k a (fun i => (u i).e) b.e ∧
     ∀ᶠ i in atTop, Valid F k a B (u i) r ∧ (u i).x.f = b.x.f + s i ∧ Room d (u i)

end Booking

/-- Ticket for departure at a given time, via chopped approximations to an
ideal old region which is quiet in this frame. -/
def Ticket (F : Seal) (k : ℕ) (a : ℝ) (c : Cargo) : Prop :=
  ∃ (B : Bridge) (_ : B.Good) (e : Embark) (_ : e.toCargo = c)
    (r₀ : ℝ) (_ : e.Good k a r₀)
    (_ : ∀ p : Sky, p.1 ∈ Embark.band a r₀ → p.2 ≠ 0 → e.S p = 0),
    ∃ r, ∃ u : ℕ → Booking, Embark.Conv k a (fun i => (u i).e) e ∧
      ∀ᶠ i in atTop, Booking.Valid F k a B (u i) r ∧ (u i).x.f.CompactTime ∧
        B.Balanced (u i).x.σ (a-r) ∧ Booking.Room F k a B 3 (u i)

/-- For allowability, we want the option to shift the departure time. -/
def allowable (F : Seal) (k : ℕ) : Set Cargo :=
  {c | ∀ a, Ticket F k a c}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
