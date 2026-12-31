module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Radiation profiles [V] F2 (definitions)

We work with constant rates. Instead of specifying radiation at the sphere
and time-partitioning, we work directly with comoving pulses. We specify
a compact *primitive* (`Config.moments` times integrated in the longitudinal
direction); this implements the vanishing moments. Along with each pulse
we move all its derivatives, polynomial multiples and primitives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Wedge

/-- Primitive of a comoving pulse, on spatial reference coordinates.
Values `(a,b)` stand for TT matrices `[[a,b],[b,-a]]`. -/
abbrev Profile := X 3 → X 2

/-- Admissibility of a stationary profile. In particular avoids the angular axis. -/
structure Valid (φ : Profile) : Prop where
  smooth : COn ⊤ φ Set.univ
  compact : HasCompactSupport φ
  offAxis : ∀ x ∈ tsupport φ, X.tail x ≠ 0

/-- Positive rotation of the plane. -/
def rot (θ : ℝ) (v : X 2) : X 2 :=
  ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

/-- Generator of rotations. -/
def turn (v : X 2) : X 2 := ![-v 1, v 0]

/-- Operators on profiles. Mul is multiplication by a coordinate. -/
inductive Letter
  | mul (i : Fin 3)
  | diff (i : Fin 3)
  | prim
deriving DecidableEq

namespace Letter

def cost : Letter → ℕ
  | mul i => if i = 0 then 1 else 0
  | diff _ => 0
  | prim => 1

def order : Letter → ℕ
  | diff _ => 1
  | _ => 0

def gain (v : Rates) : Letter → ℝ
  | mul i => wt v i
  | diff i => -wt v i
  | prim => 1

/-- Act on a profile with a given family of longitudinal primitives.
The correction in the multiplication rule is integration by parts. -/
def act : Letter → (ℕ → Profile) → ℕ → Profile
  | mul i, f, k => fun x =>
      x i • f k x - (if i = 0 then (k : ℝ) • f (k+1) x else 0)
  | diff i, f, k => pd i (f k)
  | prim, f, k => f (k+1)

end Letter

/-- Spatial words (outermost operator first). -/
abbrev Word := List Letter

/-- The comoving profile and its primitives. Primitive interpretation through `c.moments`. -/
def data (c : Config) (φ : Profile) (k : ℕ) : Profile :=
  if c.moments < k then 0 else pds (List.replicate (c.moments - k) 0) φ

namespace Word

/-- Number of primitives used up. -/
def cost (w : Word) : ℕ := (w.map Letter.cost).sum

/-- Number of differentiations. -/
def order (w : Word) : ℕ := (w.map Letter.order).sum

/-- Gain in actual weights. -/
def gain (w : Word) (v : Rates) : ℝ := (w.map (Letter.gain v)).sum

/-- Act on a profile with longitudinal primitives. -/
def act (w : Word) (f : ℕ → Profile) : ℕ → Profile :=
  w.foldr Letter.act f

/-- Profile after the operation. -/
def profile (w : Word) (c : Config) (φ : Profile) : Profile :=
  w.act (data c φ) 0

end Word

/-- Move a profile of weight r into dilated spatial coordinates (without centering). -/
def evolve (v : Rates) (r t : ℝ) (f : Profile) : Profile :=
  let d := Real.exp (v.κ * t)
  fun x => (d ^ r) • rot (2 * v.ω * t) (f (dil v d⁻¹ x))

/-- A pulse with words, in aligned coordinates, at relative time t. -/
def pulse (c : Config) (v : Rates) (φ : Profile) (w : Word) (t : ℝ) (x : X 3) : X 2 :=
  evolve v (m v + w.gain v) t (w.profile c φ) (x - focus)

/-- Amplitude generator on a word of gain r. -/
def gen (v : Rates) (r : ℝ) (u : X 2) : X 2 :=
  (v.κ * (m v + r)) • u + (2 * v.ω) • turn u

/-- Reframe a primitive: its pulse at relative time t has the old value at t+s. -/
def echo (c : Config) (v : Rates) (s : ℝ) (φ : Profile) : Profile :=
  evolve v (m v + c.moments) s φ

/-- Combine n repetitions to one profile to be used at period nL. -/
def copies (c : Config) (v : Rates) (L : ℝ) (n : ℕ) (φ : Profile) : Profile :=
  ∑ j ∈ Finset.range n, echo c v (-(j * L)) φ

/-- A schedule of profiles, indexed by integers. -/
abbrev Schedule := ℤ → Profile

/-- Total message. Terms centered at times nL.
To periodize φ, use the constant schedule `fun _ => φ`. -/
def message (c : Config) (v : Rates) (L : ℝ) (φ : Schedule) (w : Word)
    (t : ℝ) (x : X 3) : X 2 :=
  ∑' n : ℤ, pulse c v (φ n) w (t - n * L) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
