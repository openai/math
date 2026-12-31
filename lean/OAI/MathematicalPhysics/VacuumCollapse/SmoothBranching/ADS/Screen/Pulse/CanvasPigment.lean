module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasWater
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Defs

/-!
# Palette on a pencil leg

The algebra `Glyph` keeps the radial restriction/primitive properties
of a column from the wall through the burner, a Laurent neck in the
approach to the burner, and compact endpoint widths on the final segment.

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Echo
open Echo.Rays (Dir)
open scoped Matrix

section
variable [Zoom]

/-- Yaw rotation in frame Q. -/
def yaw (Q : KMat 3 3) (φ : K) (n : KS2) : KS2 :=
  KSph.toSph ((Q * turntable φ * Qᵀ) *ᵥ n.1)

/-- Stereo radius times two. -/
def rho (x : K) : K := 2 * (K.sin (x / 2) / K.cos (x / 2))

def angle (r : K) : K := 2 * K.arctan (r / 2)

def wallAngle : K := K.pi / 2

/-- Relative ball (used only with nonzero center). -/
def relBall (w : ℝ) (x : K) : Set K := {y | High w ((y - x) / x)}

end

variable [Request] [Design] [Block]

abbrev massUnit : K := mon (s 800 : ℝ)

def bodyR (x : K) : K := rho x / massUnit
def bodyAngle (r : K) : K := angle (massUnit * r)

def bottomAngle (w : ℝ) : K := bodyAngle (3 + 5 * mon w)

/-- Full leg interval, with halos at both ends. -/
def lane (w : ℝ) : Set K :=
  {x | (bottomAngle w ≤ x ∨ x ∈ relBall w (bottomAngle w)) ∧
    (x ≤ wallAngle ∨ x ∈ kBall (c 180) wallAngle)}

/-- Near the body, including a little past the burner. -/
def near (w : ℝ) : Set K :=
  {x | (bottomAngle w ≤ x ∨ x ∈ relBall w (bottomAngle w)) ∧
    (x ≤ bodyAngle (2 * burner) ∨ x ∈ relBall w (bodyAngle (2 * burner)))}

def neckWidth : K := mon (c 185 : ℝ)
def neckGap : K := massUnit * burner / neckWidth

variable [Loom]

/-- Main portion of the leg from the wall through the burner. -/
def far (P : Plan) : Set K :=
  {x | (bodyAngle burner ≤ x ∨ x ∈ relBall P.p (bodyAngle burner)) ∧
    (x ≤ wallAngle ∨ x ∈ kBall (c 180) wallAngle)}

open Classical in
/-- The reach for leg fields. -/
def reach (P : Plan) : Channel.Reach where
  dom := far P
  rad x := if Channel.Center P x then mon P.p * x
    else mon (c 180 : ℝ) + |wallAngle - x|

/-- Standing assumptions for the algebra of leg fields. -/
structure GlyphOK (P : Plan) (Q : KMat 3 3) (w : ℝ) : Prop where
  valid : ∃ k : ℝ, k ≤ c 130 ∧ P.Valid k
  origin : P.g.q 0 = 0
  present : P.g.u 0 ≠ 0
  ortho : Qᵀ * Q = 1
  width : 2 ≤ w ∧ w < s 405

/-- A leg field. Arguments are q (comoving pulse parameter), θ (phase),
x (radial angle), n (direction). -/
abbrev Rail (A : Type) := K → Channel.Field A

variable {A : Type}

/-- Domain for leg fields. -/
def onboard (S : Set K) : Set (K × Phase × K × KS2) :=
  {z | Price 0 z.1 ∧ z.2.2.1 ∈ S}

/-- Uncurried leg field. -/
def Rail.eval (f : Rail A) (z : K × Phase × K × KS2) : A :=
  f z.1 z.2.1 z.2.2.1 z.2.2.2

/-- Price bound on a leg domain. -/
def Due (S : Set K) (p : ℝ) [Prices A] (f : Rail A) : Prop :=
  ∀ (q), Price 0 q → ∀ (θ x), x ∈ S → ∀ n, Price p (f q θ x n)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Palette of leg fields. -/
structure Glyph (P : Plan) (Q : KMat 3 3) (w : ℝ) (σ : Dir) (f : Rail A) : Prop where
  bound : ∃ p, Due (lane w) p f
  lifts_coord (i : Cart.Index A) :
    LiftsOn (fun z => Cart.coord (f.eval z) i) (onboard (lane w))
  qhol (q) (hq : Price 0 q) (θ x) (hx : x ∈ lane w) (n) :
    Hol (fun t => f t θ x n) (kBall 0 q)
  color (q) (hq : Price 0 q) : Channel.Color P σ (reach P) (f q)
  both (q) (hq : Price 0 q) (θ n) :
    Neck.Both neckGap (fun X => f q θ (angle (neckWidth * X)) n)
  neutral (q) (hq : Price 0 q) (θ θ' x) (hx : x ∈ near w) (n) :
    f q θ x n = f q θ' x n
  near_hol (q) (hq : Price 0 q) (θ x) (hx : x ∈ near w) (n) :
    Hol (fun z : K × K × KS2 => f q θ z.1 (yaw Q z.2.1 z.2.2))
      (relBall w x ×ˢ kBall P.p 0 ×ˢ kBall w n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
