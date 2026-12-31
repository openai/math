module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Algebraic fields in AP gauge

Work in an advanced coordinate `v`, depth `w`, and round angles with dyad.
Depth equals the conformal factor: the physical metric is the conformal
metric times w⁻².

Component indices 0,1,2,3 : v, angular, conjugate angular, w.
The angular vectors include a scale (usually denoted e). They can be
conveniently scaled out of the sphere connection by working with fields
on spin frames and horizontal derivatives.

* `a,b,c` form a traceless connection matrix [[a,b],[c,−a]]. In a local
  trivialization, take care to **add half the imaginary dyad connection
  to a**. This is the only field so adjusted.
* `y,t,q` form a Hermitian translation matrix [[y,t],[conj t,q]].
* The pair is a physical Poincaré connection. We will read off a real
  solder form on applying the connection to a fixed position −1/w in
  a null direction. Its rescaled components give `y,z,x`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

abbrev Row := Fin 4 → ℂ
abbrev Triple := Fin 3 → ℂ

def trip {α : Type*} (a b c : α) : Fin 3 → α :=
  fun i => if i.val == 0 then a else if i.val == 1 then b else c

def quad {α : Type*} (a b c d : α) : Fin 4 → α :=
  fun i => if i.val == 0 then a else if i.val == 1 then b else if i.val == 2 then c else d

@[simp] lemma trip_0 {α} (a b c : α) : trip a b c 0 = a := rfl
@[simp] lemma trip_1 {α} (a b c : α) : trip a b c 1 = b := rfl
@[simp] lemma trip_2 {α} (a b c : α) : trip a b c 2 = c := rfl
@[simp] lemma quad_0 {α} (a b c d : α) : quad a b c d 0 = a := rfl
@[simp] lemma quad_1 {α} (a b c d : α) : quad a b c d 1 = b := rfl
@[simp] lemma quad_2 {α} (a b c d : α) : quad a b c d 2 = c := rfl
@[simp] lemma quad_3 {α} (a b c d : α) : quad a b c d 3 = d := rfl

def flip : Fin 4 → Fin 4 := quad 0 2 1 3
@[simp] lemma flip_flip (i) : flip (flip i) = i := by fin_cases i <;> rfl

/-- Reality operation, including the angular-index swap. -/
def rc (u : Row) : Row := fun i => conj (u (flip i))
@[simp] lemma rc_rc (u) : rc (rc u) = u := by ext i : 1; simp [rc]

/-- Row-column contraction. -/
def pair (u v : Row) : ℂ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def basis (i : Fin 4) : Row := fun j => if i == j then 1 else 0

def ofTriple (u : Triple) : Row := quad (u 0) (u 1) (u 2) 0
def toTriple (u : Row) : Triple := trip (u 0) (u 1) (u 2)

local macro "deriveFor " T:ident " := " S:term : command =>
  `(section
    instance : NormedAddCommGroup $T := show NormedAddCommGroup $S from inferInstance
    instance : NormedSpace ℝ $T := show NormedSpace ℝ $S from inferInstance
    instance : FiniteDimensional ℝ $T := show FiniteDimensional ℝ $S from inferInstance
   end)

/-- Poincaré connection data (excluding round background and prescribed
lapse); five generator rows with built-in vanishing of the last component
and reality of the last row. -/
def Conn := (Triple × Triple) × (Triple × Triple) × ℝ × ℂ
deriveFor Conn := (Triple × Triple) × (Triple × Triple) × ℝ × ℂ

namespace Conn

/-- Takes arbitrary rows and projects; preserves rows satisfying the
algebraic conditions in `Conn`. -/
def mk (a b c t q : Row) : Conn :=
  ((toTriple a, toTriple b), (toTriple c, toTriple t), (q 0).re, q 1)

def a (s : Conn) : Row := ofTriple s.1.1
def b (s : Conn) : Row := ofTriple s.1.2
def c (s : Conn) : Row := ofTriple s.2.1.1
def t (s : Conn) : Row := ofTriple s.2.1.2
def q (s : Conn) : Row := quad s.2.2.1 s.2.2.2 (conj s.2.2.2) 0

end Conn

/-- Connection and Weyl data, the unknowns of the AP system. -/
def State := Conn × (Fin 5 → ℂ)
deriveFor State := Conn × (Fin 5 → ℂ)

/-- Lapse coframe row. -/
def y (l : ℝ) : Row := quad l 0 0 0
def X : Row := quad 0 0 0 1

namespace State

def ofConn (c : Conn) (ψ : Fin 5 → ℂ) : State := (c, ψ)

def mk (a b c t q : Row) (ψ : Fin 5 → ℂ) : State :=
  ofConn (Conn.mk a b c t q) ψ

variable (s : State)

def conn : Conn := s.1
def psi : Fin 5 → ℂ := s.2

def a : Row := s.conn.a
def b : Row := s.conn.b
def c : Row := s.conn.c
def t : Row := s.conn.t
def q : Row := s.conn.q

/-- Weyl component for j ∈ {0,...,4}; zero otherwise. Spin j-2.
For the corresponding Weyl spinor component in physical coframe,
multiply by w to the power 1+j. -/
def ψ (j : ℕ) : ℂ := if h : j < 5 then s.psi ⟨j, h⟩ else 0

variable (w : ℝ)

/-- Rescaled angular null row. -/
def z : Row := fun i => -s.b i + w * s.t i
/-- Real row recording the difference between affine and frame covectors. -/
def k : Row := fun i => s.a i + rc s.a i + w * s.q i
def x : Row := fun i => X i + w * s.k w i

def det : ℝ := Complex.normSq (s.z w 1) - Complex.normSq (s.z w 2)

/-- Positivity of lapse and angular determinant. Guarantees a
positive frame determinant. -/
def Good (l : ℝ) : Prop := 0 < l ∧ 0 < s.det w

/-- Vector dual to z. -/
def Z : Row :=
  let u := s.z w
  let d : ℂ := s.det w
  let p := conj (u 1) / d
  let r := -conj (u 2) / d
  quad 0 p r (-(w : ℂ) * (s.k w 1 * p + s.k w 2 * r))

/-- Vector dual to y. -/
def Y (l : ℝ) : Row :=
  let u := s.z w
  fun i => (basis 0 i - u 0 * s.Z w i - conj (u 0) * rc (s.Z w) i -
    w * s.k w 0 * X i) / l

/-- Conformal metric components in the coordinate basis with dyad. -/
def metric (l : ℝ) (i j : Fin 4) : ℂ :=
  -(y l i * s.x w j + s.x w i * y l j) +
  (s.z w i * rc (s.z w) j + rc (s.z w) i * s.z w j)

end State

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
