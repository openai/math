module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Cleared denominators

For formal and oscillatory-expansion arguments it helps to work with a
polynomial before substituting the inverse metric. Since `reduced` is
at most quadratic in the inverse, the cost is just two powers of det.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

variable {R : Type*} [CommRing R]

namespace Raw

def matrix (g : Ten R) : Matrix (Fin 4) (Fin 4) R := Matrix.of (unpack g)

def det (g : Ten R) : R := (matrix g).det

def adj [Algebra ℚ R] (g : Ten R) : Ten R :=
  pack fun i j => (matrix g).adjugate i j

end Raw

variable [Algebra ℚ R]

namespace Inp

/-- Homogenize in the inverse metric, to degree two. -/
def homogen (j : Inp R) (u : Ten R) (d : R) : Ten R :=
  let f₀ := j.reduced 0
  let fp := j.reduced u
  let fm := j.reduced (-u)
  (d*d - 1) • f₀ + (half * (1+d)) • fp + (half * (1-d)) • fm

/-- det(g)² times reduced; den times F. -/
def num (j : Inp R) : Ten R :=
  j.homogen (Raw.adj j.g) (Raw.det j.g)

/-- Denominator for F. -/
def den (j : Inp R) : R := Raw.det j.g * unpack (Raw.adj j.g) 0 0

end Inp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
