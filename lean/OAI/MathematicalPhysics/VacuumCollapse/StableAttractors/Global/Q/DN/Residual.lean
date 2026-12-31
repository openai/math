module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.State

/-!
# Constraint expressions

These are residuals intended to vanish; see `Perfect` (Defs).
All depend algebraically on y, `f,1/f`, the state `s` and its
derivatives `l,n,e` in lifted `L,N,eᵢ` directions.

For torsion read the label as “component / combination of components
of the frame bracket defect” (including vertical discrepancies).
For curvature labels `a b i j`, the order here is bracket slots
`a,b`, output slot (lowered) `i`, operand `j`. Cotton defect means
`∇_a S_{bi} − ∇_b S_{ai} + d_{abiN}` in our conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Spin -/

def rot (v : X 2) (i : Fin 2) := if i = 0 then v 1 else -v 0

def rot3 (v : X 3) (i : Fin 3) := if i = 0 then v 1 else if i = 1 then -v 0 else 0

def rot2 (v : Fin 2 → X 2) (ij : Pair) :=
  rot (fun i => v i ij.snd) ij.fst + rot (v ij.fst) ij.snd

/-- Prescribed spin of a state, A part. -/
def vA (s : State) : A
  | .sLL => 0
  | .sL i => rot (sL s) i
  | .ss ij => rot2 (ss s) ij
  | .d i a => part (((i.val : ℂ) - 2) * Complex.I * dx s.1 i) a

/-- Prescribed spin, B part. -/
def vB (s : State) : B
  | .F => 0
  | .b j => rot3 (b s) j
  | .E i j => rot (fun i => E s i j) i + rot3 (E s i) j
  | .chi ij => rot2 (chi s) ij
  | .P i => rot (P s) i
  | .d i a => part (((i.val : ℂ) - 1) * Complex.I * dz s.2 i) a

/-! ## Bracket, curvature and Cotton -/

def wedge (v w : X 2) := v 0 * w 1 - v 1 * w 0
def cross3 (v w : X 3) : X 3 :=
  fun i => v (i+1) * w (i+2) - v (i+2) * w (i+1)

def eps (i j : Fin 2) : ℝ := if i = j then 0 else if i = 0 then 1 else -1

/-- `d_{Ni jL}`. -/
def coul (s : State) (i j : Fin 2) : ℝ :=
  ((if i = j then (weyl s 2).re else 0) + eps i j * (weyl s 2).im) / 2

/-- `d_{12jN}`. -/
def incoming (s : State) (j : Fin 2) :=
  (if j = 0 then (weyl s 3).im else (weyl s 3).re) / 2

variable (y : ℝ) (s : State) (e : Fin 2 → State)

/-- Prescribed vertical `[N,eᵢ]`. -/
def cNE (i : Fin 2) :=
  -y * incoming s i - wedge (P s) (mu y s i)

/-- Prescribed vertical `[e₁,e₂]`. -/
def cEE :=
  -y * (weyl s 2).re + ss s 0 0 + ss s 1 1
    - (wedge (chi s 0) (mu y s 1) + wedge (mu y s 0) (chi s 1))

/-- Torsion N,eᵢ: lapse. -/
def lapse (i : Fin 2) :=
  F (e i) - P s i - q y s i

/-- Torsion N,eᵢ: angular + vertical. -/
def twist (n : State) (i : Fin 2) (j : Fin 3) :=
  E n i j + (cross3 (b s) (E s i) j - b (e i) j) / f s
    + (∑ a, mu y s i a * E s a j) - if j = 2 then cNE y s i else 0

/-- Curvature defect Ni jL. -/
def ric (n : State) (i j : Fin 2) :=
  chi n i j - P (e i) j + (∑ a, mu y s i a * chi s a j) - P s i * P s j
    - (y * coul s i j + ss s i j)

/-- Cotton defect Li L. -/
def cop (l : State) (i : Fin 2) :=
  sL l i - sLL (e i)
    - k y s * sL s i + q y s i * sLL s
    + 2 * (∑ j, chi s i j * sL s j)
    + part (weyl s 1) i

/-- Cotton defect Li j. -/
def cot (l : State) (i j : Fin 2) :=
  ss l i j - sL (e i) j + (∑ a, chi s i a * ss s a j)
    - q y s j * sL s i + mu y s i j * sLL s + coul s j i

/-- Torsion e₁,e₂. -/
def gauss (j : Fin 3) :=
  E (e 0) 1 j - E (e 1) 0 j + cross3 (E s 0) (E s 1) j
    - if j = 2 then cEE y s else 0

/-- Curvature defect 12 jL. -/
def codazzi (j : Fin 2) :=
  chi (e 0) 1 j - chi (e 1) 0 j + q y s 1 * chi s 0 j - q y s 0 * chi s 1 j
    + y * rot (part (weyl s 1)) j - rot (sL s) j

/-- Cotton defect 12 L. -/
def col :=
  sL (e 0) 1 - sL (e 1) 0 - q y s 0 * sL s 1 + q y s 1 * sL s 0
    - (∑ j, (chi s 0 j * ss s 1 j - chi s 1 j * ss s 0 j)) + (weyl s 2).im

/-- Cotton defect 12 j. -/
def coeScr (j : Fin 2) :=
  ss (e 0) 1 j - ss (e 1) 0 j - mu y s 0 j * sL s 1 +
    mu y s 1 j * sL s 0 + incoming s j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
