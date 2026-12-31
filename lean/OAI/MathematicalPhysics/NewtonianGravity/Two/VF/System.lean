module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

/-! ## Elementary arithmetic -/

noncomputable section

/-- Operations available in polymorphic elementary formulas.

The number labeling each reciprocal or square root lets the verifier use hints.
-/
class Ops (R : Type*) where
  toAdd : Add R
  toSub : Sub R
  toMul : Mul R
  toZero : Zero R
  toOne : One R
  half : R → R
  inv : ℕ → R → R
  sqrt : ℕ → R → R

instance : Ops ℝ := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (· / 2), fun _ x => x⁻¹, fun _ x => Real.sqrt x⟩

attribute [implicit_reducible] Ops.toAdd Ops.toSub Ops.toMul Ops.toZero Ops.toOne
attribute [scoped instance low] Ops.toAdd Ops.toSub Ops.toMul Ops.toZero Ops.toOne

@[simp] theorem Ops.half_real (x : ℝ) : half x = x / 2 := rfl
@[simp] theorem Ops.inv_real (i) (x : ℝ) : Ops.inv i x = x⁻¹ := rfl
@[simp] theorem Ops.sqrt_real (i) (x : ℝ) : Ops.sqrt i x = Real.sqrt x := rfl

end

/-! ## Equations -/

abbrev State (a : Type*) := Fin 7 → a

/-- Parameters in the equations; see `model`. -/
abbrev Model (a : Type*) := Fin 10 → a

variable {a : Type*}

namespace Model

def m (q : Model a) := q 0
def r (q : Model a) := q 1
def s (q : Model a) := q 2
def c (q : Model a) := q 3
def d (q : Model a) := q 4
def k (q : Model a) := q 5
def μ (q : Model a) := q 6
def io (q : Model a) := q 7  -- reciprocal of 1+s
def cμ (q : Model a) := q 8  -- c * μ
def cs (q : Model a) := q 9  -- c * s

end Model

variable [Ops a]

open Ops (half)

def dbl (x : a) := x + x
def sqr (x : a) := x * x

/-- Parameter formulas regular on the closed mass rectangle. Here `z` models third mass times
cubed Euler gap ratio (Z in the paper). -/
def model (m y : a) : Model a :=
  let n := 1 - m
  let r := (dbl (dbl (dbl y)) - y) * Ops.inv 0 (dbl (dbl 1 + (n + dbl n)))
  let s := m * r
  let t := sqr (Ops.inv 1 (1 + r))
  let r3 := r * sqr r
  let z := (1 + s * (1 + dbl r) * t - n * r3) * Ops.inv 2 (1 + (dbl 1 + r) * t)
  let c := half ((1 + s) * Ops.inv 3 (n + m * t))
  let im := Ops.inv 4 (z + r3)
  let d := c * im
  let μ := z * im
  let k := n * s * r * Ops.inv 5 μ
  ![m, r, s, c, d, k, μ, Ops.inv 6 (1 + s), c * μ, c * s]

def equilibrium (q : Model a) : State a :=
  ![1, 0, 1, 0, 1 + q.s, 0, 1 - dbl q.d]

/-- Inverse C-distance and two components of the divided difference `(1-C/|C|^3)/r`,
where `C = 1+r*ξ^2` and `ξ = u+iv`. The extension to r=0 is regular: writing `t=|C|`, we split
`1 - C/t^3 = (t-1)/t + (t^2-C)/t^3`, using `t-1 = r*j*g`. -/
def tide (r u v : a) : Fin 3 → a :=
  let x := sqr u - sqr v
  let y := dbl (u * v)
  let l := sqr u + sqr v
  let f := x + r * l * l
  let g := f + x
  let t := Ops.sqrt 0 (1 + r * g)
  let h := Ops.inv 1 t
  let j := Ops.inv 2 (1 + t)
  let h2 := sqr h
  ![h, h * (j * g + h2 * f), 0 - h2 * (h * y)]

def shapeTide (q : Model a) (x : State a) : Fin 3 → a :=
  tide q.r (x 0) (x 1)

/-- Constraints `K`, `E`. -/
def constraints (q : Model a) (x : State a) : Fin 2 → a :=
  let K := sqr (x 2) + sqr (x 3) - dbl q.d - (sqr (x 0) + sqr (x 1)) * x 6
  let E := q.k * x 6 + sqr (x 4) + sqr (x 5)
           - dbl (q.c * (1 - q.m + q.m * shapeTide q x 0))
  ![K, E]

/-- Damped vector field. The damping is intended to make the linearization at infinity
hyperbolic, with both extra (off-constraint) modes stable.
It doesn't change solutions satisfying the constraints. -/
def rhs (q : Model a) (x : State a) : State a :=
  let u := x 0
  let v := x 1
  let P := x 2
  let Q := x 3
  let R := x 4
  let S := x 5
  let h := x 6
  let l := sqr u + sqr v
  let U := u * P - v * Q
  let V := u * Q + v * P
  let A := l * R - q.s * U
  let B := l * S - q.s * V
  let tide := shapeTide q x
  let Tx := q.cμ * tide 1
  let Ty := q.cμ * tide 2
  let fx := q.cs * tide 1 - q.c
  let fy := q.cs * tide 2
  let K := constraints q x 0
  let E := constraints q x 1
  let feedback := half (half (q.io * (q.k * K + (dbl E + E))))
  ![half (P - (A * u - B * v)),
    half (Q - (A * v + B * u)),
    half (u * h + B * Q) + l * (u * Tx + v * Ty),
    half (v * h - B * P) + l * (u * Ty - v * Tx),
    half (A * R) + B * S + l * fx - feedback,
    half (A * S) - B * R + l * fy,
    A * h + dbl (U * Tx + V * Ty) + half K]

def reflect (x : State a) : State a :=
  ![x 0, 0 - x 1, 0 - x 2, x 3, 0 - x 4, x 5, x 6]

/-- Section condition, controls and constraints imposed at seam. -/
def seam (q : Model a) (u H : a) (x : State a) : Fin 5 → a :=
  let Z := 1 + q.s * sqr (x 0)
  let L := Z * x 5 + q.k * (x 0 * x 3)
  ![x 0 - u, x 1, dbl (x 2) - H * (Z * L), constraints q x 0, constraints q x 1]

/-- Triple `B, J, G` used to check density. -/
def seamData (q : Model a) (x : State a) : Fin 3 → a :=
  let u := x 0
  let Z := 1 + q.s * sqr u
  let root := Ops.sqrt 3 Z
  let iz := Ops.inv 4 Z
  let ir := Ops.inv 5 (1 + q.r * sqr u)
  let p := q.k * u * iz
  ![root * (x 4 + p * x 2),
    root * (x 5 + p * x 3),
    Z * x 6 - dbl (q.cμ * sqr (sqr u) * ir)
      - u * (dbl (x 2 * x 4 + x 3 * x 5) + p * (sqr (x 2) + sqr (x 3)))]

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
