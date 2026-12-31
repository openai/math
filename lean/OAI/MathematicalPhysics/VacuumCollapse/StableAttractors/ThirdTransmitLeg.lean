module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import Mathlib.Basic.Complex.Basic

/-!
# Ideal paths (Kit / EBoard.Placement): data

An optical wire in the cylinder is cut into *legs*, each with one bend.
Independent inputs per leg for simultaneous tuning.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- An ideal leg. Null frame F at impact `t`:
columns k (central incoming tangent), e₁,e₂, n (past ruling pole);
g(k,n)=1, in physical metric normalized to cylinder units at time `t`.

Rotation vector `turn` and higher kicks `kick` are in this frame.
`kick j` with j≥1 controls the degree-j momentum impulse
(see `Leg.grad`). In particular j=1 controls the Jacobi STF kick. -/
structure Leg where
  start : ℝ
  stop : ℝ
  t : ℝ
  /-- Input pose at `start`. -/
  z : Ray.Phase 3
  F : Mat 4
  turn : X 2
  kick : ℕ → ℂ
deriving Inhabited

/-- Legs indexed from 0 (inclusive) to n (exclusive). -/
structure Wire where
  n : ℕ
  leg : ℕ → Leg
deriving Inhabited

namespace Leg

def toC (x : X 2) : ℂ := ⟨x 0, x 1⟩

def fromC (z : ℂ) : X 2 := ![z.re, z.im]

/-- The STF Jacobi kick and higher kicks through degree J, gradients
of harmonic polynomials in the projected transverse displacement. -/
def grad (l : Leg) (J : ℕ) (x : X 2) : X 2 :=
  fromC (star (∑ i ∈ Finset.range J, l.kick (i+1) * toC x ^ (i+1)))

/-- Turn in null frame coordinates, pole n fixed. Sends k to k+b − |b|²n/2. -/
def rotation (b : X 2) : Mat 4 :=
  ![![1, 0, 0, 0],
    ![b 0, 1, 0, 0],
    ![b 1, 0, 1, 0],
    ![-(b ⬝ᵥ b) / 2, -(b 0), -(b 1), 1]]

/-- Frame during/after the turn. -/
def frame (l : Leg) (θ : ℝ) : Mat 4 :=
  l.F.mm (rotation (θ • l.turn))

/-- Pole (past null). -/
def pole (l : Leg) : X 4 := l.F.tp 3

/-- A stage of the ideal leg: time `u`, fraction of turn completed `θ`. -/
def Stage (l : Leg) (u θ : ℝ) : Prop :=
  u ∈ Set.Icc l.start l.stop ∧ θ ∈ Set.Icc 0 1 ∧
    (u < l.t → θ = 0) ∧ (l.t < u → θ = 1)

end Leg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
