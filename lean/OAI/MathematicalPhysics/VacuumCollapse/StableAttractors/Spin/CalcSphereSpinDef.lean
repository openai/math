module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ShellRadial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spin coordinates

We identify `shell 4` with unit quaternions (scalar coordinate first),
with its action on `X 3` by conjugation. All operations extended to the
ambient spaces. See also `Global.Q` for frame lifting.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Quaternion

def toQuat : X 4 ≃L[ℝ] ℍ[ℝ] := Global.Q.quatCoord.symm

def one : X 4 := toQuat.symm 1

def mul (p q : X 4) : X 4 := toQuat.symm (toQuat p * toQuat q)

def conj (p : X 4) : X 4 := toQuat.symm (star (toQuat p))

/-- Rotation of spatial vectors (times `len p ^ 2` if p not unit). -/
def act (p : X 4) (x : X 3) : X 3 := Global.Q.rotation (toQuat p) x

/-- Rotation preserving an extra coordinate. -/
def actT (p x : X 4) : X 4 := X.cons (x 0) (act p (X.tail x))

/-- Infinitesimal generator: induces positive unit-speed rotation. -/
def gen (i : Fin 3) : X 4 := (1/2 : ℝ) • axis (X 4) i.succ

/-- Positive cyclic successor of an axis. -/
def nextAxis (i : Fin 3) : Fin 3 := i + 1

/-- Positive cyclic predecessor of an axis. -/
def prevAxis (i : Fin 3) : Fin 3 := i + 2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin
