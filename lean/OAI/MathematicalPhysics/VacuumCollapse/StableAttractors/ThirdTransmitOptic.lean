module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase

/-!
# Prescriptions for optical transmission

Basic data structures at the interface of chapters Kit and Beam.
Prescriptions use abstract Minkowski coordinates at each gate. The placement
and tuning may move each gate and its frame; no change is needed to the
prescriptions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

def Mat.IsRot {n : ℕ} (m : Mat n) : Prop :=
  m.mm m.tp = Mat.one n ∧ m.det = 1

/-- Carrier labels at a port.
The zeroth spacetime coordinate is time; the zeroth and first **label**
coordinates are transverse, and the last (index 2) is phase. -/
structure Label where
  dir : X 3
  freq : ℝ
  e₁ : X 3
  e₂ : X 3
deriving Inhabited

namespace Label

variable (L : Label)

def rows : Mat 3 := ![L.e₁, L.e₂, L.dir]

def Ok : Prop := 0 < L.freq ∧ L.rows.IsRot

def cov : X 4 := X.cons (-L.freq) (L.freq • L.dir)

def proj : Mat 3 4 := ![X.cons 0 L.e₁, X.cons 0 L.e₂, L.cov]

end Label

/-- Affine transmission and screen rotation prescribed along a wire, in
the endpoint port labels and width coordinates. -/
structure Tx where
  A : Mat 3
  d : X 3
  R : Mat 2
deriving Inhabited

namespace Tx

def go (m : Tx) (x : X 3) : X 3 := m.A.mv x + m.d

def Ok (m : Tx) : Prop :=
  m.A 2 = Mat.one 3 2 ∧ 0 < m.A.det ∧ m.R.IsRot

end Tx

/-- Quadratic phase perturbation specified in width coordinates. -/
structure Chirp where
  c : ℝ
  b : X 3
  a : Mat 3
deriving Inhabited

def Chirp.eval (p : Chirp) (x : X 3) : ℝ :=
  p.c + dotProduct p.b x + p.a.bil x x

structure Optic where
  label : Port → Label
  chirp : Port → Chirp
  /-- Indexed by outgoing (sending) port of wire. -/
  tx : Port → Tx
deriving Inhabited

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
