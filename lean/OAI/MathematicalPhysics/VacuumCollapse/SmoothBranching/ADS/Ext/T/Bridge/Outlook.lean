module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Position

/-!
# Reference venue metrics

Properties independent of the iteration: these backgrounds are
global in compact computational Cartesian coordinates. Main has no
hard part; the reference private metric here *does* include the local
hard part, as needed for a whole-disk reference metric. Thus the
low-order bounds allowing fast hard variation are pertinent. The
sharp second derivative estimates for **main** apply throughout,
with extra precision outside the core of the ring system. At late
steps it's useful that the absolute bounds continue to hold (even
as bounds expressed in terms of price degenerate to price 0).

Here:

* `Outlook`: after the stationary construction
* `Survey`: through all steps

These interfaces don't require or mention the final annuli.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart Ultra Stage Silo
open scoped ContDiff Matrix.Norms.Elementwise

section

variable [Zoom]

/-- Bound on order n derivatives. -/
def Bound (n : ℕ) (g : Cloth K) (x : KV 4) (b : K) : Prop :=
  ∀ v : Fin n → KV 4, (∀ i, size (v i) ≤ 1) → size (iterZ n g x v) ≤ b

end

variable [Request] [Design] [Forecast] [Block]

def wage : Lane → ℝ
  | .main => s 579.75
  | .disk _ => s 474

section

variable [Zoom] (m : Magnitude)

/-- Outside the ring cluster, in a condition independent of the lane. -/
def Far (x : KV 4) : Prop :=
  0.000001 * m.s ≤ |AxK.srad x - m.rad| + |x 3|

structure Range (dw : ℝ) (g : Cloth K) : Prop where
  close {x} : |AxK.srad x - 3| ≤ 0.45 →
    Price (dw * (2 * hVal)) (g x - KerrK.bl m.spin x)
  crisp {x} (q : ℝ) : 0 ≤ q → q ≤ dw * sVal →
    Low q (|AxK.srad x - m.rad| + |x 3|) → Hol g (disc q x)
  sharp {x} : |AxK.srad x - 3| ≤ 0.45 → Far m x → ∀ n ≤ 3,
    Bound n (g - KerrK.bl m.spin) x
      (m.pow (2 * hVal - s 290) / (m.s + |AxK.srad x - 3| + |x 3|)^n)
  rough₁ (x) : Bound 1 g x (m.pow (-(s 350 : ℝ)))
  rough₂ (x) : Bound 2 g x (m.pow (-2 * hVal - s 350))

/-- Extra estimates on main (or on a soft part). -/
structure Span (C : ℝ) (g : Cloth K) : Prop where
  through {x} : |AxK.srad x - 3| ≤ 0.45 → ∀ n ≤ 3,
    Bound n (g - KerrK.bl m.spin) x
      (m.pow (1.999 * hVal) / (m.pow (1.001 * hVal) + |x 3|)^n)
  one (x) : Bound 1 g x (K.real C)
  two (x) : Bound 2 g x (m.pow (-(s 350 : ℝ)))
  two_far {x} : Far m x → Bound 2 g x (K.real C)

structure View (dw C : ℝ) (l : Lane) (mz : K) (g : Cloth K) (r : Hy (Cloth ℝ)) : Prop where
  coarse (x) : ∀ n ≤ 12,
    Bound n g x (m.pow (-(if l = .main then s 580 else s 480 : ℝ)))
  firm : Fill.Firm (dw * wage l) l mz g r
  rate : RateZ r (Set.univ : Set (KV 4)) 0 (dw * wage l)
  symm : Ev (∀ x, (r x).IsSymm)
  mink : Ev (∀ x, 4 ≤ Ax.srad x → r x = eta 4)
  toric (h : l = .main) : Ev (∀ x, Ax.ToricAt r x ∧ Ax.ReversibleAt r x)
  range : Range m dw g
  span : l = .main → Span m C g

structure Exclusion (w : ℝ) (f : KV 4 → K) (raw : Hy (V 4 → ℝ)) : Prop where
  models : ModelsOn f raw Set.univ
  width : UniformZ w f
  rate : RateZ raw (Set.univ : Set (KV 4)) 0 w
  smooth : Ev (ContDiff ℝ ∞ raw)
  price : Price 0 f
  time (t x) : f (AxK.shiftT t x) = f x
  rot (z x) : f (AxK.rot z x) = f x
  rev (x) : f (AxK.rev x) = f x

end

variable [Vista]

def axle (l : Lane) : K :=
  if l = .main then 1 else K.of T.mz

def venue (l : Lane) : Cloth K :=
  shadowZ (KV 4) (KMat 4 4) (Vista.venue l)

def off : KV 4 → K :=
  shadowZ (KV 4) K Vista.off

/-- The constants in low-order estimates can be fixed before the schedule. -/
class Outlook where
  C : ℝ
  one_le : 1 ≤ C
  view (l) : View .base 1 C l (axle l) (venue l) (Vista.venue l)
  real (l) : Ev (∀ x, |Ax.srad x - 3| ≤ 0.45 →
    ‖Vista.venue l x - Kerr.bl holeSpin x‖ ≤ d ^ s 400)
  exclusion : Exclusion (s 476) off Vista.off

variable [Outlook] [Script]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

def nowOffR : Hy (V 4 → ℝ) :=
  fun [_] => @Vista.off _ _ _ _ _ Scenario.world

def nowOff : KV 4 → K := shadowZ (KV 4) K nowOffR

def nowAxle : K :=
  if Scenario.lane = .main then 1 else K.of
    (if Scenario.lane = .main then 1 else
      letI : UIdx := Scenario.world
      T.mz)

example [Aperture] : nowAxle = Scenario.hall.mz := rfl

example [Aperture] : nowOff = Scenario.hall.off := rfl

end

attribute [local instance] Scenario.calendar

class Survey : Prop where
  view [Zoom] [Desk] [Desk.Compact] [Scenario] :
    View Scenario.mag Calendar.dw Outlook.C Scenario.lane nowAxle Scenario.venue
      Scenario.point.venue
  exclusion [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Exclusion (Calendar.dw * s 476) nowOff nowOffR

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
