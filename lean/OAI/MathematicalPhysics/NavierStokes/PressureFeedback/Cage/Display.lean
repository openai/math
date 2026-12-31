module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Oculus

/-!
# Prices and positions on the films

The supplied motions are the full joined patch in solver placement,
and the sites through late times. We derive rough prices for the
resulting Eulerian fields; no exterior comparison yet.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Cage

open Analysis.AsymptoticField Set HarmonicTransfer Guard BufferedCylinder Material ChamberPackets
open ReferenceMotion
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## A secure region inside the main chamber

In nominal slot variables, measured by the II room seal. Through
parking there's a fixed radial chamber; afterwards we use the moving
region already secured by the first motion.
-/

section
variable [Scale] [Params] [Day] [Hall] [Farm] [Plate]

/-- The patch, through its playing time. -/
abbrev hearth (t : 𝓡) := Plate.seen 0 t 8

/-- Margin around any point of the patch. -/
abbrev moat (t : 𝓡) := ReferenceMotion.gap (depth 0 t)

/-- Inner region of the nominal chamber. Use at `t ∈ dSpan`. -/
def Secure (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  (t ≤ Day.park ∧ ‖x‖ ≤ 1) ∨ (Day.launch ≤ t ∧ x ∈ hearth t)

class Security [Rooms] : Prop where
  close {t x y} : t ∈ dSpan → Secure t y → ‖x - y‖ ≤ micro 300 →
    ‖x‖ ≤ 1 ∧ 0.9999 ≤ Rooms.d t x

end

/-!
## K placement claims

* The joined film correctly transports vorticity.
* The late patch has the same image as the reference; it can use
  different labels. Its positions and speeds are also compared here.
* Both motions ride at nominal velocity.

Inputs to cage estimates. No exterior stability or kernel claim here.
-/

section
open MovingDomain ReturnCalibration

variable [Scale] [p : Params] [Basin] [Coupon] [Repinning.Base]
  [ReelClock] [Day] [Hall] [Farm] [Plate]

abbrev stretch := Real.exp (1.099 * p.B 700)

/-- Vorticity transport with a single velocity snapshot. -/
structure Driven (ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (t : 𝓡) (v : AsymptoticVector3 → AsymptoticVector3) : Prop where
  sol : cdiv univ (ω t) = 0
  eqn (x : AsymptoticVector3) :
    dirDerivWithin univ 1 (ω · x) t + dirDerivWithin univ (v x)
      (ω t) x = dirDerivWithin univ (ω t x) v x

open Inventory in
/-- On the joined film. Through its full workspace.
Empties outside the film are part of `covered`. -/
class Display [Inventory] : Prop where
  smooth : RankOneShear.Smooth ReelClock.span Basin.ω
  compact : RankOneShear.CompactThrough ReelClock.span Basin.ω
  deep {t} : t ∈ ReelClock.span → t ≤ onset + 3 * cpowN (-p.S 208) →
    ∀ x, ‖Basin.ω t x‖ ≤ micro 310
  covered {t} : t ∈ ReelClock.span → Function.support (Basin.ω t) ⊆
    (fun x => y.Y (t, x, 0)) '' Ω
  place {t x} : t ∈ ReelClock.span → x ∈ Ω → Secure t (y.Y (t, x, 0))
  late_place {t x} : t ∈ late → x ∈ Ω → y.Y (t, x, 0) ∈ hearth t
  rides {t x} : t ∈ ReelClock.span → x ∈ Ω →
    y.dot (t, x, 0) = (weather + Basin.wind) t (y.Y (t, x, 0))
  steers {t} : t ∈ ReelClock.span → ∀ v,
    (∀ x ∈ Ω, y.dot (t, x, 0) = v (y.Y (t, x, 0))) → Driven Basin.ω t v
  omega {t x} : t ∈ ReelClock.span → x ∈ Ω →
    Basin.ω t (y.Y (t, x, 0)) = y.F (t, x, 0) *ᵥ l.η (x, 0)
  small {t x} : t ∈ ReelClock.span → x ∈ Ω →
    ∀ β, ‖y.F (t, x, β) *ᵥ l.η (x, β)‖ ≤ stretch
  speed {t x} : t ∈ ReelClock.span → x ∈ Ω →
    ∀ β, ‖VR.labJac y.dot (t, x, β) * (y.F (t, x, β))⁻¹‖ ≤ stretch

abbrev slip (t) := gap (depth 0 t) * micro 304

namespace Sites

/-- On the sites: full passive replay and old/new comparison. -/
class Spans [Sites] : Prop where
  reg : ∃ U, IsOpen U ∧ late ×ˢ yard 8 ⊆ U ∧ RegularOn Y U
  image {t} : t ∈ late → freeze Y t '' yard 8 = hearth t
  jac {z} : z ∈ late ×ˢ yard 8 →
    (frame Y z).det ≠ 0 ∧ ‖frame Y z‖ ≤ large 876 ∧ ‖(frame Y z)⁻¹‖ ≤ large 876
  rides {z} : z ∈ late ×ˢ yard 8 → MovingDomain.dot Y z = (weather + Basin.wind) z.1 (Y z)
  near {t x} : t ∈ late → x ∈ yard 8 →
    ∃ x' ∈ yard 8, ‖Y (t, x) - Plate.y 0 (t, x')‖ ≤ slip t ∧
      ‖MovingDomain.dot Y (t, x) - MovingDomain.dot (Plate.y 0) (t, x')‖ ≤ slip t

end Sites

end

/-! ## Riding with the nominal velocity -/

open ReelClock Inventory

section
wvariable Security

lemma Secure.inside {t x} (h : Secure t x) (ht : t ∈ dSpan) :
    ‖x‖ ≤ 1 ∧ 0.9999 ≤ Rooms.d t x :=
  Security.close ht h (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le)

wvariable Forecast Basin

lemma Secure.adapt {t x} (h : Secure t x) (ht : t ∈ dSpan) :
    (weather + Basin.wind) t x = u t x :=
  let b := h.inside ht
  congrArg (· + _) (Forecast.core ht (lt_of_lt_of_le (by norm_num) b.2) b.1).symm

wvariable Display Slots

lemma Display.run {t x} (ht : t ∈ span) (hx : x ∈ Ω) :
    y.dot (t, x, 0) = u t (y.Y (t, x, 0)) :=
  (Display.rides ht hx).trans ((Display.place ht hx).adapt (Slots.span_d ht))

end

section
wvariable Display

lemma Display.lift {t z} (ht : t ∈ span) (h : Basin.ω t z ≠ 0) :
    ∃ x ∈ Ω, l.η (x, 0) ≠ 0 ∧ y.Y (t, x, 0) = z := by
  obtain ⟨x, hx, rfl⟩ := Display.covered ht h
  exact ⟨x, hx, fun e => h (by rw [Display.omega ht hx, e, Matrix.mulVec_zero]), rfl⟩

end

/-!
## Reading both shots

The labels are passive through joins; not all spatial derivatives
are cheap everywhere. We have two rates, sharp in the active zones
and coarse elsewhere.
-/

section
open VR

variable [Scale] [Params] [Inventory]

abbrev exposeFrame {α : Sort*} (g : Pt → α) (t : 𝓡) (β : VR.Ang) := fun x => g (t, x, β)
abbrev fee := bill 877
abbrev sharpRate := bill 877.01

structure Focus (z : Footage) (η : AsymptoticVector3 × VR.Ang → AsymptoticVector3) : Prop where
  sharp {t x} : t ∈ I → x ∈ Ω → (s.A x ≤ 0.8 ∨ s.B x ≤ 0.8) → ∀ β,
    JetBound (Metric.closedBall 0 sharpRate⁻¹) (exposeFrame z.Y t β) x fee ∧
    JetBound (Metric.closedBall 0 sharpRate⁻¹) (exposeFrame z.dot t β) x fee
  eta (x) (β) : JetBound (Metric.closedBall 0 sharpRate⁻¹) (fun v => η (v, β)) x fee

/-- Spatial widths on the joined film in label coordinates. -/
class Meter : Prop where
  full : Focus y l.η
  muted : Focus y.mute l.muted
  coarse {t x} : t ∈ I → x ∈ Ω →
    JetBound (Metric.closedBall 0 VR.rough⁻¹) (exposeFrame y.Y t 0) x fee

end

/-!
## Companion prices and positions

Rough global spatial width. This does not yet compare exterior
velocities, which will require the sites-motion input.
-/

section
variable [Scale] [Params] [ReelClock] [Basin] [Day] [Hall]

/-- Prices of the Col vorticity and velocity. -/
class Jib [Cloud] [Plate] [Farm] : Prop where
  field : RankOneShear.Smooth ReelClock.span Basin.ω
  amplitude {t} : t ∈ ReelClock.span → ∀ x, ‖Basin.ω t x‖ ≤ stretch
  safe {t x} : t ∈ ReelClock.span → Basin.ω t x ≠ 0 → Secure t x
  late_support {t} : t ∈ late → Function.support (Basin.ω t) ⊆ hearth t
  deep {t} : t ∈ deep → ∀ x, VGap Basin.wind 0 (micro 310) t x
  wind : RankOneShear.Smooth ReelClock.span Basin.wind

  smooth : RankOneShear.Smooth ReelClock.span u
  sol {t} : t ∈ ReelClock.span → cdiv univ (u t) = 0
  rough {t} : t ∈ ReelClock.span → ∀ x, VGap u 0 stretch t x
  jet {t} : t ∈ ReelClock.span → ∀ x,
    JetBound (Metric.closedBall 0 (micro 877.3)) (u t) x (large 877.3)

end

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes
