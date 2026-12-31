module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinRaw
public import Mathlib.Analysis.Complex.Basic

/-!
# Local Einstein Taylor kernels

For [V] C,D. On raw two-tensor components; internally projects metrics to
the symmetric part. The local linearization includes gauge; antisymmetric
part treated elliptically. Stress convention densitized contravariant Einstein,
multiplied by `len x ^ 2`. Taylor coefficients include `1/n!`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay

set_option autoImplicit false

/-- Derivative slot, ordered outermost first. -/
inductive Dr
  | val
  | one (i : Fin 4)
  | two (i j : Fin 4)
deriving Fintype, DecidableEq, Inhabited

def Dr.word : Dr → List (Fin 4)
  | .val => []
  | .one i => [i]
  | .two i j => [i, j]

abbrev Slot := Dr × Fin 4 × Fin 4

/-- Differential order. -/
def deg (s : Slot) := s.1.word.length

abbrev MX (R : Type) := Fin 4 → Fin 4 → R

/-- Two-jet of raw matrix components. -/
abbrev Jt (R : Type) := Slot → R

variable {R : Type}

def mat (u : Jt R) (d : Dr) : MX R := fun i j => u (d, i, j)

def base [Zero R] (A : MX R) : Jt R
  | (.val, i, j) => A i j
  | _ => 0

section

variable [RCLike R]

def scale (k : ℝ) (u : Jt R) : Jt R := fun s => (k ^ deg s) • u s

/-- Jets in coordinates scaled by `r`. -/
def jet (r : ℝ) (u : X 4 → MX R) (x : X 4) : Jt R :=
  scale r fun s => pds s.1.word u x s.2.1 s.2.2

/-- Jet at `x`, with Euclidean length of `x` as length unit (puts a factor `len x`
on each derivative). Zero at `x=0` provided `u 0 = 0`, the usual convention;
thus `L`, `Q`, `T` automatically zero there. -/
def atx (u : X 4 → MX R) (x : X 4) : Jt R := jet (len x) u x

/-- Real-exponential symbol jet, without factors of i. -/
def expo (ξ : X 4) (A : MX R) : Jt R :=
  fun s => ((s.1.word.map ξ).prod : ℝ) • A s.2.1 s.2.2

/-- Frequency jet, with factors of i. -/
def plane (ξ : X 4) (A : MX ℂ) : Jt ℂ :=
  fun s => Complex.I ^ deg s * expo ξ A s

def sym (A : MX R) : MX R := fun i j => (A i j + A j i) / 2
def skew (A : MX R) : MX R := A - sym A

end

open ER

def ten (g : Jt ℝ) (i : Dr) : Ten ℝ := pack (mat g i)

def met (g : Jt ℝ) : Mat 4 := unpack (ten g .val)
def inv (g : Jt ℝ) : Ten ℝ := pack (met g).inv

def p1 (g : Jt ℝ) (i : Fin 4) : Ten ℝ := ten g (.one i)
def p2 (g : Jt ℝ) (i j : Fin 4) : Ten ℝ := ten g (.two i j)

def gamma (g : Jt ℝ) (k : Fin 4) : Mat 4 := unpack (Raw.gamma (inv g) (p1 g) k)

/-- Densitized contravariant Einstein, on jets in scaled coordinates. -/
def E (g : Jt ℝ) : Mat 4 :=
  let ri := Raw.ric (inv g) (p1 g) (p2 g)
  let ei := Raw.rev (ten g .val) (inv g) ri
  Real.sqrt |(met g).det| • unpack (Raw.raiseBoth (inv g) ei)

/-- Metric gauge kernel and antisymmetric elliptic extension.

On symmetric inputs the gauge term `Z C` simplifies to minus symmetrized reference
covariant derivative of plain divergence, times length squared.
-/
def gc (bg u : Jt ℝ) : Mat 4 :=
  let a : Mat 4 := fun i j =>
    -(∑ k, unpack (p2 u i k) k j)
    + ∑ m, gamma bg m i j * ∑ k, unpack (p1 u k) k m
  sym a - ∑ k, skew (mat u (.two k k))

/-! Taylor coefficient arrays. -/

def d (g : Jt ℝ) (i : Slot) : Mat 4 := pd i E g

def q (g : Jt ℝ) (i j : Slot) : Mat 4 := (1/2 : ℝ) • pds [i, j] E g

def t (g : Jt ℝ) (i j k : Slot) : Mat 4 := (1/6 : ℝ) • pds [i, j, k] E g

def l (bg g : Jt ℝ) (i : Slot) : Mat 4 := d g i + gc bg (axis (Jt ℝ) i)

variable [RCLike R]

def cx (A : Mat 4) : MX R := fun i j => A i j

/-- Pure metric linearization. -/
def dE (g : Jt ℝ) (u : Jt R) : MX R := ∑ i, u i • cx (d g i)

/-- Linearization with gauge. -/
def lin (bg g : Jt ℝ) (u : Jt R) : MX R := ∑ i, u i • cx (l bg g i)

/-- Quadratic Taylor form. -/
def quad (g : Jt ℝ) (u v : Jt R) : MX R :=
  ∑ i, ∑ j, (u i * v j) • cx (q g i j)

/-- Cubic Taylor form. -/
def cub (g : Jt ℝ) (u v w : Jt R) : MX R :=
  ∑ i, ∑ j, ∑ k, (u i * v j * w k) • cx (t g i j k)

/-- Pure metric linearization principal symbol (frequency convention). -/
def dsym (g : Mat 4) (ξ : X 4) (u : MX R) : MX R :=
  -dE (base g) (expo ξ u)

/-- Linearization principal symbol (frequency convention). -/
def lsym (g : Mat 4) (ξ : X 4) (u : MX R) : MX R :=
  -lin 0 (base g) (expo ξ u)

/-- Quadratic principal symbol (frequency convention). -/
def qsym (g : Mat 4) (ξ : X 4) (u : MX R) (η : X 4) (v : MX R) : MX R :=
  -quad (base g) (expo ξ u) (expo η v)

/-- Cubic principal symbol (frequency convention). -/
def tsym (g : Mat 4) (ξ : X 4) (u : MX R) (η : X 4) (v : MX R)
    (ζ : X 4) (w : MX R) : MX R :=
  -cub (base g) (expo ξ u) (expo η v) (expo ζ w)

/-- Local linearization on punctured region (does **not** include cap term). -/
def L (bg g : X 4 → Mat 4) (u : X 4 → MX R) : X 4 → MX R :=
  fun x => lin (atx bg x) (atx g x) (atx u x)

def Q (g : X 4 → Mat 4) (u v : X 4 → MX R) : X 4 → MX R :=
  fun x => quad (atx g x) (atx u x) (atx v x)

def T (g : X 4 → Mat 4) (u v w : X 4 → MX R) : X 4 → MX R :=
  fun x => cub (atx g x) (atx u x) (atx v x) (atx w x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay
