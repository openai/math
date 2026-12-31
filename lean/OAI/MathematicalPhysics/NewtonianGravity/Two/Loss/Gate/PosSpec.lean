module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.HoloSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wall
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EscapeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate

open Hol Euler Set Filter Triple
open scoped Topology unitInterval Matrix.Norms.Operator

/-! ## General launch notation

Middle coordinates at energy h are `p = (2 bStar ρ, v)`, `ρ` square root radius.
-/

/-- Reverse time. -/
def reverse (p : Plane) : Plane := (p.1, -p.2)

@[simp] theorem reverse_reverse (p : Plane) : reverse (reverse p) = p :=
  Prod.ext rfl (neg_neg _)

variable (m : Wedge) (D M : Wall)

/-- Square root radius. -/
def rad (p : Plane) : ℝ := p.1 / (2 * m.bStar)

def start (h : ℝ) (p : Plane) : State :=
  m.launch M (h * rad m p ^ 2) p.2

@[simp] theorem q_start (h : ℝ) (p : Plane) : (start m M h p).q = h * rad m p ^ 2 := rfl

theorem rev_start (h : ℝ) (p : Plane) : (start m M h p).rev = start m M h (reverse p) :=
  m.rev_launch ..

structure Hyper (h : ℝ) (p : Plane) : Prop where
  pos : 0 < p.1
  hyper : m.Hyper D (start m M h p)

/-- Hyperbolic end action in terms of the speed. -/
def action (h : ℝ) (p : Plane) : ℝ :=
  D.split.k m / √(m.speed D (rad m p) (start m M h p) ^ 2 - 2 * h)

/-! ## Crossing rectangle -/

/-- The cutoff time `t` in the global collinear flow. -/
structure Crossing (A : Atlas) (h₀ : ℝ) (p₀ : Plane) (t : ℝ) (f : I × I → Plane) : Prop where
  continuous : Continuous f
  incoming (u) : Hyper m D M (1/2) (reverse (f u))
  cutoff (u) : ¬ m.Contact D.other (m.flow (start m M (1/2) (f u)) t)
  gap (x y) : action m D M (1/2) (reverse (f (x, 0))) <
    action m D M (1/2) (reverse (f (y, 1)))
  left (y) :
    (1/2, f (0, y)) ∈ connectedComponentIn A.dom (h₀, p₀) ∧
      m.Direct D (start m M (1/2) (f (0, y))) t
  right (y) : ¬ m.Clear D (start m M (1/2) (f (1, y))) t

/-! ## Hyperbolic coordinates -/

variable (mid : JSect → RPt 2) -- at energy 1/2 only

/-- Germ from middle coordinates to an outgoing chart. -/
structure Terminal (O : Plane → Mat) (p : Plane) (F : JSect → Sect) : Prop where
  analytic : AnalyticAt ℝ F (onCol p)
  collinear : ∀ᶠ q in 𝓝 p, (F (onCol q)).1 = 0
  action_eq : ∀ᶠ q in 𝓝 p, (F (onCol q)).2.1 = action m D M (1/2) q
  odd_eq : ∀ᶠ q in 𝓝 p, odd F q = O q
  canonical : ∀ᶠ u in 𝓝 (onCol p), Symp.Preserves (portForm 2) (portForm 2)
    (fderiv ℝ (fun v => F (u.1, v)) u.2)
  reflection : ∀ᶠ u in 𝓝 (onCol p),
    F (-u.1, -u.2.1, u.2.2) = (-(F u).1, (F u).2)
  speed : ∀ᶠ u in 𝓝 (onCol p),
    Tendsto (fun q => ‖q.2.1‖ ^ 2) (tailFilter D.split m (1/2) (mid u) .future)
      (𝓝 (1 + (D.split.k m / (F u).2.1) ^ 2))

structure Frames (A : Atlas) (U O : Plane → Mat) : Prop where
  incoming {p} : Hyper m D M (1/2) (reverse p) →
    AnalyticAt ℝ (action m D M (1/2) ∘ reverse) p ∧ AnalyticAt ℝ U p ∧ Special (U p)
  outgoing {p} : Hyper m D M (1/2) p →
    AnalyticAt ℝ (action m D M (1/2)) p ∧ AnalyticAt ℝ O p ∧ Special (O p)
  terminal {p} : Hyper m D M (1/2) p → ∃ F, Terminal m D M mid O p F
  tran {p} : (1/2, p) ∈ A.dom → A.tran (1/2) p = O p * (U p)⁻¹

/-- Data for the positive-energy test. -/
structure Hinge (A : Atlas) (h₀ : ℝ) (p₀ : Plane) : Prop where
  dom (p) : (1/2, p) ∈ A.dom ↔ Hyper m D M (1/2) (reverse p) ∧ Hyper m D M (1/2) p
  vert (p) : A.vert (1/2) p =
    (action m D M (1/2) (reverse p), action m D M (1/2) p)
  crossing : ∃ t f, Crossing m D M A h₀ p₀ t f
  frames : ∃ U O, Frames m D M mid A U O

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate
