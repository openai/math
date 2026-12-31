module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Quay

/-!
# Contract for making coordinates

Given loop and normal positions as in `Quay`, this produces all
chart and inverse fields. We have a recipe over the reals; our
guarantees are in the zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Board

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Quay

/-- Maps for use in raw spine data. -/
structure Maps where
  chart : V 4 → V 4
  pitch : V 4 → ℝ
  unchart : (ℝ × ℝ) × V 4 → V 4
  gauss : ℝ × V 4 → V 4
  ungauss : ℝ × V 4 → V 4

section

variable [Zoom] (b : Spine K) (r : Hy Maps)

open Function (uncurry)

/-- Using the recipe to specify chart fields. -/
structure Read : Prop where
  chart : b.chart = shadowExt r.chart
  pitch : b.pitch = shadowExt r.pitch
  unchart : uncurry b.unchart = shadowExt r.unchart
  gauss : uncurry b.gauss = shadowExt r.gauss
  ungauss : uncurry b.ungauss = shadowExt r.ungauss

/-- Guarantees for raw fields. -/
structure Fits (u : Pin) (w : ℝ) : Prop where
  chart : ModelsOn b.chart r.chart u.band
  pitch : b.PitchRaw w r.pitch
  unchart : ModelsOn (uncurry b.unchart) r.unchart b.branches
  gauss : ModelsOn (uncurry b.gauss) r.gauss u.cabin
  ungauss : ModelsOn (uncurry b.ungauss) r.ungauss b.udom
  pitch_tame : TameZ r.pitch (u.tube b)
  chart_tame : TameZ r.chart u.band
  gauss_tame : TameZ r.gauss u.cabin

end

structure Protocol where
  make : Pin → BeltR → Boost ℝ → Roll ℝ → Maps
  δ : ℝ

def cost (w : ℝ) : ℝ := 10^12 * w

variable [Request] [Design] [Block] [Ridge] [Loop]

/-- Used with valid input and the required smallness. -/
structure Applied (c : Protocol) [Zoom]
    (u : Pin) (a : Belt) (b : Spine K) (r : Roll K) (w : ℝ) (m : Hy Maps) : Prop where
  rig : Rig u a b w
  follows : Follows u a b r w
  small : a.mag.pow 1 < K.real c.δ
  read : Read b m
  recipe : ∃ (ar : Hy BeltR) (br : Hy (Boost ℝ)) (rr : Hy (Roll ℝ)),
    a.Link ar ∧ b.boost.Link br ∧ Quay.Link u r rr ∧
    Ev ((m : Maps) = c.make u ar br rr)

/-- Two loop families close on the neighborhood (zero normal
parameter). -/
def Close [Zoom] (u : Pin) (r r' : Roll K) (f : ℝ) : Prop :=
  ∀ p s, u.Room p 0 → Price f (r.z p 0 s - r'.z p 0 s)

/-- Coordinates are obtained as promised, and the pitch fields
are stable under small changes. -/
class Theory where
  protocol : Protocol
  pos : 0 < protocol.δ
  works [Zoom] {u a b r w m} : Applied protocol u a b r w m →
    Housing u a b r (cost w) ∧ Fits b m u (cost w)
  compare [Zoom] {u a b r w m b' r' w' m'} :
    Applied protocol u a b r w m → Applied protocol u a b' r' w' m' →
    ∀ f, Close u r r' f → ∀ X, Price f (b.pitch X - b'.pitch X)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Board
