module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Arcade

/-!
# Propagating waves through echoes

Input kinematics + packet. Key conclusions:

* Given a packet supported on the outgoing side ("early" depth),
  an echo still sings: same payload ceiling on the labels allowed,
  and no deterioration of the widths. This includes the case of a
  very long echo taking a wave all the way out of the box.
* Even for packets *not* supported early, we can propagate label
  accounting (**armor**): given that the output too sings in the box,
  nonempty frequency output already occurred at input with the same
  label and related location. For short-chord echoes, the propagation
  distance is tiny even though we allow long gaps.
* **Hard support**: preservation of tight emission localization, on
  input with empty mode absent and supported inside the box and angular
  aperture. Unlike the armor rule this tracks propagation globally
  (all the way to negative depth).

Used in ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open Clip Geo.Echo

/-- Chamber calibration for emission into the next station year. -/
structure Step (c : Chance) (s : Slip) : Prop where
  prices : s.dialPrices = c.y.nextDialPrices
  fee : s.x = c.f
  menu : s.oldPage = c.m

variable {B : Type}

/-- Transfer on songs. Spectator selection may be arbitrary in (θ, sky). -/
def xfer (E : Move B) (b : K → KV 3 → B) (F : Road.Song) : Road.Song :=
  fun z => E (b z.1 z.2.1) (fun Y => F (z.1, z.2.1, Y)) z.2.2

/-- Upper support rule in the echo chamber. -/
def Early (c : Chance) (s : Slip) (F : Road.Song) : Prop :=
  ∀ ⦃u θ a⦄, InRange s (u 2) → F (θ, a, c.b.pocketChart u) ≠ 0 →
    Chance.fog (u 2) (2 * c.emit.width)

/-- Positions linked by propagation of a nonempty mode. -/
def Jump (c : Chance) (s : Slip) (u v : KV 4) : Prop :=
  (Price (0.9 * c.ω) (v - u) ∧ u 2 ≤ v 2) ∨
    (u 2 = v 2 ∧ legA c.b s u v ∧ ∃ h, v 3 = u 3 + h ∧ CheckA c.b u h v)

/-- No empty mode in the box. -/
def Tight (f : Gateway) (F : Road.Song) : Prop :=
  ∀ ⦃u⦄, u ∈ f.c.box → ∀ θ a, f.road.proj F 0 (f.road.point θ a u) = 0

/-- Tight and inside box and aperture. -/
structure Sheath (f : Gateway) (s : Slip) (F : Road.Song) : Prop where
  tight : Tight f F
  inside {u θ a} : InRange s (u 2) → F (f.road.point θ a u) ≠ 0 →
    u ∈ f.c.box ∧ f.c.d.Ap f.c.b 505 (u 3)

/-- Echo verdicts for one gateway. -/
structure HearsEcho (f : Gateway) (s : Slip) (E : Move B) : Prop where
  passive {g : K → (KV 4 → KC)} {X} :
    (∀ t ∈ delta, Lifts (g t)) →
    (∀ Y ∈ Atrium f.c.b s, Arc (fun t => g t Y)) →
    X ∈ Atrium f.c.b s → ∀ b : K → B, Arc (fun t => E (b t) (g t) X)
  early {F} : Lifts F → Early f.c s F → ∀ b, Early f.c s (xfer E b F)
  fresh {n F} : n ≤ f.c.wall → Lifts F → f.road.Sings n F →
    Early f.c s F → ∀ b, f.road.Sings n (xfer E b F)
  armor {n F b} : n ≤ f.c.wall → Lifts F → f.road.Sings n (xfer E b F) →
    ∀ ⦃u θ a ℓ⦄, ℓ ≠ 0 → f.road.pay.Allowed f.c.wall ℓ → u ∈ f.c.box →
      f.road.proj (xfer E b F) ℓ (f.road.point θ a u) ≠ 0 →
      ∃ v ∈ f.c.box, Jump f.c s u v ∧ f.road.proj F ℓ (f.road.point θ a v) ≠ 0
  sheath {n F} : n ≤ f.c.wall → Lifts F → f.road.Sings n F →
    Sheath f s F → ∀ b, Sheath f s (xfer E b F)
  tight_step {n F} : n ≤ f.c.wall → Lifts F → f.road.Sings n F →
    Sheath f s F →
    ∀ ⦃b u θ a⦄, InRange s (u 2) → xfer E b F (f.road.point θ a u) ≠ 0 →
      ∃ v ∈ f.c.box, Price (0.9 * f.c.ω) (v - u) ∧ F (f.road.point θ a v) ≠ 0

/-- Echo propagation theorem for the station solve. -/
class Seance [Request] [Design] [Forecast] [Zoom] : Prop where
  echo {B : Type} {f : Gateway} {s : Slip} {E : Move B} :
    f.Usable → Step f.c s → (LGood f.c.b s E ∨ AGood f.c.b s E) → HearsEcho f s E

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
