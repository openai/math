module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

inductive Wall
  /-- bc contact -/
  | A
  /-- ab contact -/
  | B
deriving DecidableEq

noncomputable section

namespace Wall

def other : Wall → Wall | A => B | B => A

def sgn : Wall → ℝ | A => 1 | B => -1

/-- Index of the outer body. -/
def idx : Wall → Fin 3 | A => 0 | B => 2

@[simp] theorem other_A : A.other = B := rfl
@[simp] theorem other_B : B.other = A := rfl
@[simp] theorem other_other (D : Wall) : D.other.other = D := by cases D <;> rfl
@[simp] theorem sgn_A : A.sgn = 1 := rfl
@[simp] theorem sgn_B : B.sgn = -1 := rfl
@[simp] theorem sgn_other (D : Wall) : D.other.sgn = -D.sgn := by cases D <;> simp

theorem sgn_sq (D : Wall) : D.sgn ^ 2 = 1 := by cases D <;> simp

end Wall

abbrev Wedge := Fin 3 → ℝ

namespace Wedge

open Real Set Wall

variable (m : Wedge)

def Pos := ∀ i, 0 < m i

def mass (D : Wall) := m D.idx

def total := m 0 + m 1 + m 2

/-- Binary reduced mass -/
def mu (D : Wall) := m 1 * m.mass D.other / (m 1 + m.mass D.other)

/-- Outer reduced mass -/
def muOut (D : Wall) := m.mass D * (m 1 + m.mass D.other) / m.total

def alpha := arccos (√(m 0 * m 2 / ((m 0 + m 1) * (m 1 + m 2))))

/-- Measure from D instead of A. -/
def ang (D : Wall) (θ : ℝ) :=
  match D with
  | A => θ
  | B => m.alpha - θ

@[simp] theorem ang_A (θ : ℝ) : m.ang A θ = θ := rfl
@[simp] theorem ang_B (θ : ℝ) : m.ang B θ = m.alpha - θ := rfl

@[simp] theorem ang_ang (D : Wall) (θ : ℝ) : m.ang D (m.ang D θ) = θ := by
  cases D <;> simp

theorem ang_other (D : Wall) (θ : ℝ) : m.ang D.other θ = m.alpha - m.ang D θ := by
  cases D <;> simp

theorem ang_mem_Icc (D : Wall) {θ : ℝ} (h : θ ∈ Icc 0 m.alpha) :
    m.ang D θ ∈ Icc 0 m.alpha := by
  cases D
  · exact h
  · exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem ang_mem_Ioo (D : Wall) {θ : ℝ} (h : θ ∈ Ioo 0 m.alpha) :
    m.ang D θ ∈ Ioo 0 m.alpha := by
  cases D
  · exact h
  · exact ⟨sub_pos.mpr h.2, sub_lt_self _ h.1⟩

/-- Physical gap of the binary (at unit radius). -/
def gap (D : Wall) (θ : ℝ) := sin (m.ang D θ) / √(m.mu D)

def span (θ : ℝ) := m.gap A θ + m.gap B θ

def K0 (D : Wall) := m 1 * m.mass D.other * √(m.mu D)

/-- Potential on the unit arc -/
def V (θ : ℝ) :=
  m 1 * m 2 / m.gap A θ + m 1 * m 0 / m.gap B θ + m 0 * m 2 / m.span θ

def V' := deriv m.V

def V'' := deriv m.V'

def reg (θ : ℝ) := sin θ * sin (m.alpha - θ)

/-- Regularized potential on the closed arc -/
def regV (θ : ℝ) :=
  m.K0 A * sin (m.alpha - θ) + m.K0 B * sin θ + m.reg θ * (m 0 * m 2 / m.span θ)

/-- Euler angle from D -/
def theta (D : Wall) :=
  m.ang D (Classical.epsilon fun θ => θ ∈ Ioo 0 m.alpha ∧ m.V' θ = 0)

theorem ang_theta (D : Wall) : m.ang D (m.theta A) = m.theta D := rfl

theorem theta_other (D : Wall) : m.theta D.other = m.alpha - m.theta D :=
  m.ang_other _ _

def star := m.V (m.theta A)

def bStar := √(2 * m.star)

def ratio (D : Wall) := m.gap D (m.theta A) / m.gap D.other (m.theta A)

def nu := (m.V'' (m.theta A) / m.star - 1) / 2

/-! Jacobi force coefficients, as functions of slope s = y/x -/

def nearCoef (D : Wall) := m.mass D.other / (m 1 + m.mass D.other) / √(m.mu D)

def farCoef (D : Wall) := m 1 / (m 1 + m.mass D.other) / √(m.mu D)

/-- At outer coordinate x=1 and slope s, the opposite binary gap. -/
def nearGap (D : Wall) (s : ℝ) := (√(m.muOut D))⁻¹ - m.nearCoef D * s

/-- At x=1 and slope s, total span. -/
def farGap (D : Wall) (s : ℝ) := (√(m.muOut D))⁻¹ + m.farCoef D * s

def F (D : Wall) (s : ℝ) :=
  m.mass D * m 1 / m.nearGap D s + m.mass D * m.mass D.other / m.farGap D s

def F' (D : Wall) := deriv (m.F D)

def H (D : Wall) (s : ℝ) := m.F D s + s * m.F' D s

def K (D : Wall) (s : ℝ) := m.K0 D - s ^ 2 * m.F' D s

def d (D : Wall) := √(m.H D 0 / (m.star * cos (m.theta D)))

end Wedge
end
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
