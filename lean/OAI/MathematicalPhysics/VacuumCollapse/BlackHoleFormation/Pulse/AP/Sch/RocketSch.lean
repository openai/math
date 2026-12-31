module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemState
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Stationary epochs

These are boosted Schwarzschild fields in AP gauge. We verify them directly
as exact solutions of the AP system; we won't need to identify them up to
isometry.

Geometrically, take a constant-in-time translation lapse `L = 1 + a·n`, where
`a` is a subunit vector; write `λ = √(1−|a|²)`. Under a Möbius transformation
of the sphere scaling lengths by `λ/L`, `v' = λ v`, `r' = r L / λ`, an ingoing
Schwarzschild metric of mass `m / λ³` pulls back to

  `2 L dv dr + 2 r dv dL + r² q − (λ² − 2 m/(r L)) dv²`.

In particular it keeps the round metric on the screens, and so can fit
before or after an ideal short pulse without any spatial diffeomorphism
at the splice. Its mass aspect is simply `m/L³`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open scoped ComplexConjugate

variable (a : V 3) (m : ℝ)

/-- Translation shift. -/
def shift : Scri.Shift := (1, a)

/-- Tilt, constant in time. -/
def tilt : Scri.Tilt := fun _ => shift a

def ell (N : V 3) : ℝ := 1 + a ⬝ᵥ N

def Pos : Prop := ∀ N, rad N = 1 → 0 < ell a N

def lapse (p : Pt) : ℝ := ell a (n p.u)

/-- Mass aspect. -/
def mass (u : Q) : ℝ := m / ell a (n u) ^ 3

/-- Radial speed (radius, as opposed to depth) of a graph,
at zero angular gradient, at direction `N` and depth `w`. -/
def rate (N : V 3) (w : ℝ) : ℝ := 1 - ell a N / 2 - w * m / ell a N ^ 2

def bill (u : Q) : Scri.Bill := (mass a m u, 0, 0)

/-- Algebraic model. `l` is lapse, `M` mass aspect, `k` the dyad derivative of lapse. -/
def model (w l M k : ℂ) : State :=
  let T := k / l
  .mk
    (quad (w^2 * M * l / 2) 0 0 0)
    (quad 0 (-1) 0 0)
    (quad (w^2 * M * conj k) 0 (1/2 - w*M) 0)
    (quad k 0 0 0)
    (quad (1 - l/2 - 2*w*M*l) 0 0 0)
    ![6*w^2*M*conj T^2, -3*w*M*conj T, M, 0, 0]

/-- The boosted stationary field. -/
def state (p : Pt) : State :=
  model p.w (lapse a p) (mass a m p.u) (dyad p.u a)

/-- Rest-frame specialization. -/
def rest (w : ℝ) : State := model w 1 m 0

@[simp] theorem ell_zero (N) : ell 0 N = 1 := by simp [ell]
@[simp] theorem lapse_zero : lapse 0 = fun _ => 1 := by funext; simp [lapse]

@[simp] theorem tilt_zero : tilt 0 = Scri.level := rfl
@[simp] theorem mass_zero (u) : mass 0 m u = m := by simp [mass]
@[simp] theorem state_zero (p) : state 0 m p = rest m p.w := by simp [state, rest, dyad]
@[simp] theorem bill_zero (u) : bill 0 m u = (m, 0, 0) := by simp [bill]
@[simp] theorem pos_zero : Pos 0 := by intro N _; simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch
