module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Wedge domains

See [V] H1 and ESlow. Domain definitions in *aligned* coordinates.
A `Drum` stores data for a collection of domains. The main domains are
closed in good cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl

/-- Wedge domain data. -/
structure Drum where
  /-- Fixed spatial position of axis (marked ray). -/
  o : X 3
  /-- Source rates. -/
  b : Rates
  /-- Pulled-back radial defining function, negative inside. -/
  r : X 4 → ℝ
  /-- Upper barrier width. -/
  upper : ℝ
  /-- Lower barrier width (negative). -/
  lower : ℝ
  /-- Spatial patch radius in coordinate norm, for imposing the upper graph. -/
  patch : ℝ
  /-- Angular threshold in anisotropic radius.
  In the wedge, through twenty times this threshold the whole barrier interval is present. -/
  tail : ℝ
deriving Inhabited

namespace Drum
variable (D : Drum)

def pt (τ v : ℝ) (θ : X 2) : X 4 := X.cons τ (D.o + X.cons v θ)
def axis (τ : ℝ) : X 4 := X.cons τ D.o
def rel (p : X 4) : X 3 := X.tail p - D.o
def v (p : X 4) : ℝ := D.rel p 0
def θ (p : X 4) : X 2 := X.tail (D.rel p)
def ρ (p : X 4) : ℝ := rho D.b (D.θ p)
def hi (θ : X 2) : ℝ := barrier D.b D.upper θ
def lo (θ : X 2) : ℝ := barrier D.b D.lower θ

/-- Uncut radial domain. -/
def full : Set (X 4) := {p | p ∈ tube 1 ∧ D.r p ≤ 0}

/-- Cut by a graph on the patch. -/
def below (h : ℝ → X 2 → ℝ) : Set (X 4) :=
  {p | p ∈ D.full ∧ (‖D.rel p‖ < D.patch → D.v p ≤ h (p 0) (D.θ p))}

/-- Wedge domain. -/
def wedge : Set (X 4) := D.below fun _ => D.hi

/-- Barrier with profile. `χ` a function of ρ/d, 0 for lower, 1 for upper. -/
def graph (χ : ℝ → ℝ) (d : ℝ) (θ : X 2) : ℝ :=
  barrier D.b (D.lower + χ (rho D.b θ / d) * (D.upper - D.lower)) θ

/-- Profile lower for ratio ≤1, upper for ratio ≥2. -/
def step (x : ℝ) : ℝ := Real.smoothTransition (x-1)

/-- Patch of thickness `d` switched to the lower graph. -/
def cutAt (d : ℝ) : Set (X 4) := D.below fun _ => D.graph step d

/-- Smaller static domain used for extension of regular fields.
The boundary switches to the lower graph for ρ ≤ 2 tail. -/
def core : Set (X 4) := D.cutAt (2*D.tail)

/-- Comoving depth, smoothly capped beyond tail threshold of D. -/
def moving (τc τ : ℝ) : ℝ :=
  let d := depth D.b τc τ
  d + step (d / D.tail) * (2*D.tail - d)

/-- Dynamic domain, with profile advected in the tail. Outflow is only
asserted while `depth D.b τc τ ≤ D.tail`. -/
def morph (χ : ℝ → ℝ) (τc : ℝ) : Set (X 4) :=
  D.below fun τ => D.graph χ (D.moving τc τ)

/-- Frequently-used morph with step profile. -/
def cut (τc : ℝ) : Set (X 4) := D.morph step τc

/-- Between the barriers. -/
def band (a : ℝ) : Set (X 4) :=
  {p | D.ρ p ≤ a ∧ D.v p ∈ Set.Icc (D.lo (D.θ p)) (D.hi (D.θ p))}

/-- Away from the aligned axis. -/
def punct : Set (X 4) := {p | X.tail p ≠ D.o}

/-- Rectangular zone around the narrowing end. -/
def cove (a : ℝ) : Set (X 4) :=
  {p | D.ρ p ≤ a ∧ |D.v p| ≤ (D.upper - D.lower + 2) * a}

/-- Domain raised by a constant vertical thickness. -/
def raise (d : ℝ) : Set (X 4) :=
  D.below fun _ θ => D.hi θ + d

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
