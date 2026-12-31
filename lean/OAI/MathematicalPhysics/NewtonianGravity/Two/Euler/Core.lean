module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Set

@[expose] public section

/-- Collinear scale-free state in coordinates `(q, theta, v, n)`. -/
abbrev State := ℝ × ℝ × ℝ × ℝ

namespace State
variable (z : State)

/-- Energy times mass radius. -/
def q : ℝ := z.1

/-- Wedge angle measured from wall A. -/
def theta : ℝ := z.2.1

/-- Dimensionless radial velocity. -/
def v : ℝ := z.2.2.1

/-- Regularized angular velocity. -/
def n : ℝ := z.2.2.2

/-- Additional slowing factor, ensuring no finite-time blowup. -/
def slow : ℝ := (1 + z.q^2 + z.v^2)⁻¹

/-- Time reversal. -/
def rev : State := (z.q, z.theta, -z.v, -z.n)

lemma ext {z z' : State} (hq : z.q = z'.q) (hθ : z.theta = z'.theta)
    (hv : z.v = z'.v) (hn : z.n = z'.n) : z = z' :=
  Prod.ext hq (Prod.ext hθ (Prod.ext hv hn))

section
variable (h a b c : ℝ)
@[simp] lemma q_mk : q (h,a,b,c) = h := rfl
@[simp] lemma theta_mk : theta (h,a,b,c) = a := rfl
@[simp] lemma v_mk : v (h,a,b,c) = b := rfl
@[simp] lemma n_mk : n (h,a,b,c) = c := rfl
end

@[simp] lemma q_rev : z.rev.q = z.q := rfl
@[simp] lemma theta_rev : z.rev.theta = z.theta := rfl
@[simp] lemma v_rev : z.rev.v = -z.v := rfl
@[simp] lemma n_rev : z.rev.n = -z.n := rfl
@[simp] lemma rev_rev : z.rev.rev = z := ext rfl rfl (neg_neg _) (neg_neg _)
@[simp] lemma slow_rev : z.rev.slow = z.slow := by simp only [slow, q_rev, v_rev, neg_sq]

lemma slow_pos : 0 < z.slow :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)) (sq_nonneg _))

end State

namespace Wedge
variable (m : Wedge)

/-- Filled-in `reg * w²`. -/
def u (z : State) : ℝ :=
  m.regV z.theta / m.star + m.reg z.theta * (z.q / m.star - z.v^2)

/-- Valid states are in the closed wedge with `n² = reg * u`. -/
structure Valid (z : State) : Prop where
  pos : m.Pos
  theta_mem : z.theta ∈ Icc 0 m.alpha
  sq : z.n^2 = m.reg z.theta * m.u z

/-- No contact. -/
def Interior (z : State) : Prop := z.theta ∈ Ioo 0 m.alpha

/-- Wall contact. -/
def Contact (D : Wall) (z : State) : Prop := m.ang D z.theta = 0

/-- Angular velocity (off the walls). -/
def w (z : State) : ℝ := z.n / m.reg z.theta

/-- At v = ±1 the corresponding Euler rest point. -/
def euler (v : ℝ) : State := (0, m.theta .A, v, 0)

/-- Launch from the wall. -/
def launch (D : Wall) (q v : ℝ) : State := (q, m.ang D 0, v, 0)

/-- Slowing from McGehee time. -/
def rate (z : State) : ℝ := z.slow * m.reg z.theta

/-- Angular partial of `reg * u`. -/
def spin (z : State) : ℝ :=
  deriv (fun θ => m.reg θ * m.u (z.q, θ, z.v, 0)) z.theta

/-- Regularized equations for scale-free state. -/
def field (z : State) : State :=
  (m.rate z * z.v * z.q,
   z.slow * z.n,
   (z.slow * m.u z + m.rate z * z.q / m.star) / 2,
   (z.slow * m.spin z - m.rate z * z.v * z.n) / 2)

/-- Outer Jacobi coordinate at square root radius `ρ`. -/
def x (D : Wall) (ρ : ℝ) (z : State) : ℝ := ρ^2 * Real.cos (m.ang D z.theta)

/-- Inner Jacobi coordinate at square root radius `ρ`. -/
def y (D : Wall) (ρ : ℝ) (z : State) : ℝ := ρ^2 * Real.sin (m.ang D z.theta)

/-- Physical outer velocity, including at D (but not valid at the other wall). -/
def x' (D : Wall) (ρ : ℝ) (z : State) : ℝ :=
  m.bStar / ρ *
    (z.v * Real.cos (m.ang D z.theta) - D.sgn * z.n / Real.sin (m.ang D.other z.theta))

/-- Physical inner velocity (off the walls). -/
def y' (D : Wall) (ρ : ℝ) (z : State) : ℝ :=
  m.bStar / ρ *
    (z.v * Real.sin (m.ang D z.theta) + D.sgn * m.w z * Real.cos (m.ang D z.theta))

section
variable (z : State) (D : Wall) (q v : ℝ)
@[simp] lemma q_launch : (m.launch D q v).q = q := rfl
@[simp] lemma theta_launch : (m.launch D q v).theta = m.ang D 0 := rfl
@[simp] lemma v_launch : (m.launch D q v).v = v := rfl
@[simp] lemma n_launch : (m.launch D q v).n = 0 := rfl
@[simp] lemma q_euler : (m.euler v).q = 0 := rfl
@[simp] lemma theta_euler : (m.euler v).theta = m.theta .A := rfl
@[simp] lemma v_euler : (m.euler v).v = v := rfl
@[simp] lemma n_euler : (m.euler v).n = 0 := rfl

@[simp] lemma rev_launch : (m.launch D q v).rev = m.launch D q (-v) :=
  State.ext rfl rfl rfl neg_zero
@[simp] lemma rev_euler : (m.euler v).rev = m.euler (-v) :=
  State.ext rfl rfl rfl neg_zero

@[simp] lemma u_rev : m.u z.rev = m.u z := by
  simp only [u, State.theta_rev, State.q_rev, State.v_rev, neg_sq]
@[simp] lemma rate_rev : m.rate z.rev = m.rate z := by
  simp only [rate, State.theta_rev, State.slow_rev]
@[simp] lemma contact_rev : m.Contact D z.rev ↔ m.Contact D z := .rfl
@[simp] lemma interior_rev : m.Interior z.rev ↔ m.Interior z := .rfl
@[simp] lemma w_rev : m.w z.rev = -m.w z := neg_div _ _

lemma Valid.rev {m : Wedge} {z : State} (hz : m.Valid z) : m.Valid z.rev :=
  ⟨hz.pos, hz.theta_mem,
    by rw [State.n_rev, State.theta_rev, u_rev, neg_sq]; exact hz.sq⟩
end

namespace Ambient

/-! For the flow definitions we use the analytic locus of the
extended vector field (including log-square-root radius, clock and masses). -/

abbrev Space := (Wedge × State) × (ℝ × ℝ)

def rhs (p : Space) : Space :=
  let m := p.1.1
  let z := p.1.2
  ((0, m.field z), m.rate z * z.v / 2, m.rate z * Real.exp p.2.1 ^ 3 / m.bStar)

private def analyticVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) : VF E where
  dom := {p | AnalyticAt ℝ f p}
  vec := f
  isOpen := isOpen_analyticAt ℝ f
  contDiff := fun _ hp => (AnalyticAt.contDiffAt hp).contDiffWithinAt

end Ambient
end Wedge
end

public section
namespace Wedge
open Ambient

def Ambient.system : VF Space := analyticVF rhs

lemma Ambient.system_dom : system.dom = {p | AnalyticAt ℝ rhs p} := Eq.refl _
lemma Ambient.system_vec : system.vec = rhs := Eq.refl _

variable (m : Wedge)

/-- Global flow (on valid states). -/
def flow (z : State) (t : ℝ) : State :=
  (Ambient.system.flow t ((m,z),0,0)).1.2

/-- Square root radius multiplier. -/
def R (z : State) (t : ℝ) : ℝ :=
  Real.exp (Ambient.system.flow t ((m,z),0,0)).2.1

/-- Physical clock when starting at unit radius. -/
def T (z : State) (t : ℝ) : ℝ :=
  (Ambient.system.flow t ((m,z),0,0)).2.2

lemma Ambient.flow_def (z : State) (t : ℝ) :
    m.flow z t = (system.flow t ((m,z),0,0)).1.2 := Eq.refl _
lemma Ambient.R_def (z : State) (t : ℝ) :
    m.R z t = Real.exp (system.flow t ((m,z),0,0)).2.1 := Eq.refl _
lemma Ambient.T_def (z : State) (t : ℝ) :
    m.T z t = (system.flow t ((m,z),0,0)).2.2 := Eq.refl _

lemma R_pos (z : State) (t : ℝ) : 0 < m.R z t := Real.exp_pos _

private lemma initial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : VF E) (p : E) : X.flow 0 p = p := by
  by_cases h : 0 ∈ X.times p
  · obtain ⟨_, _, hi, hf⟩ := X.flow_spec h
    exact hf.trans hi
  · exact X.flow_of_notMem h

@[simp] lemma flow_zero (z : State) : m.flow z 0 = z := by
  rw [Ambient.flow_def, initial]

@[simp] lemma R_zero (z : State) : m.R z 0 = 1 := by
  rw [Ambient.R_def, initial]
  exact Real.exp_zero

@[simp] lemma T_zero (z : State) : m.T z 0 = 0 := by
  rw [Ambient.T_def, initial]

end Wedge
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

/-!
## Physical coordinates along the collinear flow

With initial square root radius `ρ`. Capitals `X` `Y` evaluate `x` `y` along
the flow. The primes in `X'` `Y'` refer to differentiation w.r.t. the
**physical** clock; `clock'` is derivative w.r.t. flow time.
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge

variable (m : Wedge) (D : Wall) (ρ : ℝ) (z : State)

def clock (t : ℝ) : ℝ := ρ^3 * m.T z t

def clock' (t : ℝ) : ℝ :=
  m.rate (m.flow z t) * (ρ * m.R z t)^3 / m.bStar

def X (t : ℝ) : ℝ := m.x D (ρ * m.R z t) (m.flow z t)

def Y (t : ℝ) : ℝ := m.y D (ρ * m.R z t) (m.flow z t)

def X' (t : ℝ) : ℝ := m.x' D (ρ * m.R z t) (m.flow z t)

def Y' (t : ℝ) : ℝ := m.y' D (ρ * m.R z t) (m.flow z t)

@[simp] lemma clock_zero : m.clock ρ z 0 = 0 := by rw [clock, T_zero, mul_zero]

@[simp] lemma X_zero : m.X D ρ z 0 = m.x D ρ z := by
  rw [X, R_zero, mul_one, flow_zero]

@[simp] lemma Y_zero : m.Y D ρ z 0 = m.y D ρ z := by
  rw [Y, R_zero, mul_one, flow_zero]

@[simp] lemma X'_zero : m.X' D ρ z 0 = m.x' D ρ z := by
  rw [X', R_zero, mul_one, flow_zero]

@[simp] lemma Y'_zero : m.Y' D ρ z 0 = m.y' D ρ z := by
  rw [Y', R_zero, mul_one, flow_zero]

/-! ## Scaling -/

lemma clock_mul (c t : ℝ) : m.clock (c * ρ) z t = c^3 * m.clock ρ z t := by
  rw [clock, clock, mul_pow, mul_assoc]

lemma x_mul (c : ℝ) : m.x D (c * ρ) z = c^2 * m.x D ρ z := by
  rw [x, x, mul_pow, mul_assoc]

lemma y_mul (c : ℝ) : m.y D (c * ρ) z = c^2 * m.y D ρ z := by
  rw [y, y, mul_pow, mul_assoc]

private lemma div_scale (a b c r : ℝ) : a / (c * r) * b = (a / r * b) / c := by
  rw [mul_comm c, ← div_div, div_mul_eq_mul_div]

lemma x'_mul (c : ℝ) : m.x' D (c * ρ) z = m.x' D ρ z / c :=
  div_scale _ _ _ _

lemma y'_mul (c : ℝ) : m.y' D (c * ρ) z = m.y' D ρ z / c :=
  div_scale _ _ _ _

lemma X_mul (c t : ℝ) : m.X D (c * ρ) z t = c^2 * m.X D ρ z t := by
  rw [X, X, mul_assoc, x_mul]

lemma Y_mul (c t : ℝ) : m.Y D (c * ρ) z t = c^2 * m.Y D ρ z t := by
  rw [Y, Y, mul_assoc, y_mul]

lemma X'_mul (c t : ℝ) : m.X' D (c * ρ) z t = m.X' D ρ z t / c := by
  rw [X', X', mul_assoc, x'_mul]

lemma Y'_mul (c t : ℝ) : m.Y' D (c * ρ) z t = m.Y' D ρ z t / c := by
  rw [Y', Y', mul_assoc, y'_mul]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge
