module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitOptic

/-!
# Gates in spacetime and their labels

Data to couple optical wires, tuning, and carrier waves. See Kit.1,
Kit.4, Thread.3, Far.1. We use actual cylinder time slices for launching.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Number of derivatives through which to tune flatness. -/
def Ep.gateD [Epoch] : ℕ := 20 * Epoch.num Ep.a_stage

/--
Gate chart, in the convention **cylinder → local Minkowski coordinates**.
Here x is the gate center; Ω² times pullback Minkowski targets the cylinder
metric in its gate jet. At x the coordinates are centered at 0.
-/
structure Sill where
  x : X 4
  coords : X 4 → X 4
  omega : X 4 → ℝ
deriving Inhabited

namespace Sill

variable (s : Sill)

def time : ℝ := s.x 0

/-- The slice through the gate center, parametrized by absolute spatial position. -/
def slice : X 3 → X 4 := X.cons s.time

/-- Translation in time. -/
def shift (d : ℝ) : Sill :=
  let w := X.cons d (0 : X 3)
  ⟨s.x + w, fun z ↦ s.coords (z - w), fun z ↦ s.omega (z - w)⟩

/-- Inverse branch nearest a specified center in the domain (when such exists). -/
def nearestInv {n : ℕ} (f : X n → X n) (o y : X n) : X n :=
  Classical.epsilon (fun z ↦ f z = y ∧ ∀ w, f w = y → dist z o ≤ dist w o)

def inv : X 4 → X 4 := nearestInv s.coords s.x

def coframe : Mat 4 := jac s.coords s.x

variable (L : Label)

/-- Linear carrier spacetime covector at the center. -/
def cov : X 4 := s.coframe.tp.mv L.cov

/-- Gate-center phase-space point, for this port. -/
def center : Ray.Phase 3 := (X.tail s.x, X.tail (s.cov L))

/-- Plane (unchirped) labels in gate coordinates, not ray propagated. -/
def plane (z : X 4) : X 3 := L.proj.mv (s.coords z)

variable [Epoch] [Cur] (c : Chirp)

/--
Nominal extension of port labels from gate slice.
Last component is the phase with the chirp included. **Not**
the actual eikonal off slice.
-/
def nominal (z : X 4) : X 3 :=
  let y := s.plane L z
  y + Pi.single 2 (Ep.K.val⁻¹ * c.eval (Ep.H.val • y))

def labels (x : X 3) : X 3 := s.nominal L c (s.slice x)

def position : X 3 → X 3 := nearestInv (s.labels L c) (X.tail s.x)

/-- Launch pose from prescribed labels `y`, at cylinder time `s.time`. -/
def pose (y : X 3) : Ray.Phase 3 :=
  let x := s.position L c y
  (x, jac (s.labels L c) x 2)

end Sill

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
