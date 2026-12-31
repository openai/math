module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar

/-!
# Tipping a stationary pilot

Linear transverse rotations, and the bulk load needed for a slowly
changing rotation. In particular the mark matrix against this
load on transverse rotations is invertible, by the torque flux.

Compare ADS; here we use a spherical inner boundary
and the annular width estimates of our pilot. We include control of
the actual family of oriented pilots at arbitrary positive tilt price.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Ext

section

variable [Zoom]

/-- A stationary linear response of growth order k, turned on in the far region.
We have regularity even at width zero; this doesn't assume the same for
the pilot through its whole exterior. -/
structure Thrust (k : ℤ) (f : KV 2 → SS.Ten) : Prop where
  base (a) : Pipe 0 0 1 k (f a)
  vanish (a) : ∀ x ∈ extAF 0, srad x ≤ 7 → f a x = 0
  bound {a q} : Price q a → ∀ j, BoundAF 0 j (-(k:ℝ)) q (f a)
  turn (z a) : Set.EqOn (SS.turnTen z (f a)) (f (rot2 (-z) a)) (extAF 0)
  linear : ∀ x ∈ extAF 0, IsLinearMap K (fun a => f a x)
  lifts : LiftsOn (Function.uncurry f) (Set.univ ×ˢ extAF 0)

/-- Rotated pilots and linear responses. -/
structure Gimbal (P : Pilot) : Prop where
  sway_thrust : Thrust (-2) (sway P)
  transom_thrust : Thrust 1 (transom P)
  tilt_thrust : Thrust (-3) (tilt P)
  A_thrust : Thrust (-3) (fun a => SS.A P (transom P a))

  tilt_eq (a) :
    Set.EqOn (tilt P a) (-chop P.g (transom P a)) (extAF P.width)
  div_tilt (a) :
    Set.EqOn (EE.Spot.divDen P.g (tilt P a)) 0 (extAF P.width)
  torque (a v) :
    SS.mark P (SS.A P (transom P a)) v =
      16 * K.pi * P.spin * (a 0 * v 2 - a 1 * v 1)

  base {a} : Price 0 a → Pipe 0 0 1 (-2) (sigma P a - P.g)
  near {a} : Price 0 a → ∀ x ∈ extAF 0, srad x ≤ 7 → sigma P a x = P.g x
  zero : sigma P 0 = P.g
  turn (z) {a} : Price 0 a →
    Set.EqOn (SS.turnTen z (sigma P a)) (sigma P (rot2 (-z) a)) (extAF P.width)
  lifts : LiftsOn (Function.uncurry (sigma P)) ({a | Price 0 a} ×ˢ extAF P.width)
  hol {a} : Price 0 a → ∀ x ∈ extAF P.width,
    Hol (Function.uncurry (sigma P)) (disc 0 a ×ˢ discAF P.width x)
  deriv : ∀ x ∈ extAF P.width, ∀ a, difZ (fun b => sigma P b x) 0 a = sway P a x

  bound {a b q} : Price 0 a → Price 0 b → Price q (a - b) →
    ∀ j, BoundAF 0 j 2 q (sigma P a - sigma P b)
  tangent {a b v q} : 0 ≤ v → Price v a → Price v b → Price q (a - b) →
    ∀ j, BoundAF 0 j 2 (q + v) (sigma P a - sigma P b - sway P (a - b))

  metric {a} : Price 0 a → ∀ x ∈ extAF P.width, EE.Spot.IsMetricAt (sigma P a) x
  vacuum {a} : Price 0 a → Set.EqOn (EE.Spot.ricci (sigma P a)) 0 (extAF P.width)

end

class TiltTheory : Prop where
  gimbal : ∀ [Zoom] {P : Pilot}, P.Good → Gimbal P

  pinion_zero : ∀ [Zoom], pinion 0 = 1
  pinion_neg : ∀ [Zoom] a, pinion (-a) = (pinion a)ᵀ
  pinion_orth : ∀ [Zoom] a, (pinion a)ᵀ * pinion a = 1
  pinion_det : ∀ [Zoom] a, (pinion a).det = 1
  pinion_price : ∀ [Zoom] a, Price 0 (pinion a)
  pinion_rot : ∀ [Zoom] z a x,
    rot z (action (pinion a) x) = action (pinion (rot2 z a)) (rot z x)
  pinion_hol : ∀ [Zoom] {a}, Price 0 a → Hol pinion (disc 0 a)
  pinion_lifts : ∀ [Zoom], Lifts pinion

  srad_orientate : ∀ [Zoom] a x, srad (orientate a x) = srad x
  orientate_neg : ∀ [Zoom] a x, orientate (-a) (orientate a x) = x
  orientate_rot : ∀ [Zoom] z a x,
    rot z (orientate a x) = orientate (rot2 z a) (rot z x)
  orientate_hol : ∀ [Zoom] {a}, Price 0 a → ∀ x ∈ punctured,
    Hol (Function.uncurry orientate) (disc 0 a ×ˢ discAF 0 x)
  orientate_lifts : ∀ [Zoom], Lifts (Function.uncurry orientate)

  -- Restrict a pipe of width zero (e.g. a thrust field) to any tuned scales.
  restrict_pipe : ∀ [Zoom] {k} {f : SS.Ten},
    Pipe 0 0 1 k f → ∀ {w p T}, Tuned w p T → Pipe w p T k f

export TiltTheory
  (gimbal pinion_zero pinion_neg pinion_orth pinion_det pinion_price
   pinion_rot pinion_hol pinion_lifts srad_orientate
   orientate_neg orientate_rot orientate_hol orientate_lifts)
namespace Pipe
export TiltTheory (restrict_pipe)
end Pipe

variable [Zoom] [TiltTheory] {k : ℤ} {f : KV 2 → SS.Ten} {w p : ℝ} {T : K}

lemma Thrust.pipe (hf : Thrust k f) (ht : Tuned w p T) (a : KV 2) :
    Pipe w p T k (f a) :=
  (hf.base a).restrict_pipe ht

lemma Gimbal.pipe {P : Pilot} (h : Gimbal P) (ht : Tuned w p T)
    {a : KV 2} (ha : Price 0 a) : Pipe w p T (-2) (sigma P a - P.g) :=
  (h.base ha).restrict_pipe ht

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip
