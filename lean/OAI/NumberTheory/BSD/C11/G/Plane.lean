module
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Basic.Real.Star

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G

/-- Degree matrix (or test) on the real plane. -/
abbrev Plane := Herm (Fin 2) ℝ

namespace Plane

def i (flip : Bool) : Fin 2 := if flip then 1 else 0
def j (flip : Bool) : Fin 2 := if flip then 0 else 1

/-- Auxiliary twist with mixed signature. -/
def twist (flip : Bool) (N : ℕ) : Herm (Fin 2) ℤ :=
  Herm.diag (fun k => if k = i flip then (N : ℤ) else -(N : ℤ))

def b : ℝ := 99 / 100

def basis (k : Fin 2) : Plane := Herm.outer (Pi.single k 1)

def A (flip : Bool) : Plane := basis (i flip) + b^2 • basis (j flip)

def B (flip : Bool) : Plane := basis (i flip) + (b⁻¹)^2 • basis (j flip)

/-- Primitive integral direction, positive or negative as specified by `pos`. -/
def p (flip pos pm : Bool) : Fin 2 → ℤ :=
  fun k => if k = i flip then (if pos then 100 else 99)
    else (if pm then 1 else -1) * (if pos then 99 else 100)

/-- A transverse probe. -/
def transverse (flip pos pm : Bool) : Fin 2 → ℝ :=
  fun k => if k = i flip then 1 else
    (if pm then -1 else 1) * (if pos then b⁻¹ else b)

end Plane
end OAI.NumberTheory.BSD.C11.G
