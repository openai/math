module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lorentzian linear algebra: conventions

* `bil g v w`: pairing in metric (matrix) `g`.
* `pull g A`: pullback by linear map (matrix) `A`.
* `Lorentz g`: signature `-++...`.
* `Cone`: a *time-oriented* metric (raw data; `Good` bundles the conditions).
  Convenience e.g. `(c : Cone n)`, `c.g : Mat n n`, `c.time v` future timelike,
  `c.causal v` future causal (includes zero), `c.temporal p` future-increasing differential.

Uses plain vectors `V n` both for vectors and covectors (`p ⬝ᵥ v`).
Standard matrix syntax: `A *ᵥ v`, `Aᵀ`, `A⁻¹`.
Lower and raise by `g *ᵥ v` and `g⁻¹ *ᵥ p`.
Use `g.PosDef` for Riemannian signature.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open scoped Matrix

variable {m n : ℕ}

/-- Pairing of two column vectors by a covariant 2-tensor. -/
def bil (g : Mat n n) (v w : V n) : ℝ := v ⬝ᵥ g *ᵥ w

/-- Pullback of a covariant 2-tensor by a linear map. -/
def pull (g : Mat n n) (A : Mat n m) : Mat m m := Aᵀ * g * A

/-- Left inverse of `A` by orthogonal projection, in the nondegenerate case. -/
def proj (g : Mat n n) (A : Mat n m) : Mat m n := (pull g A)⁻¹ * Aᵀ * g

structure Lorentz (g : Mat n n) : Prop where
  isSymm : g.IsSymm
  exists_neg : ∃ v, bil g v v < 0
  perp_pos : ∀ {v w}, bil g v v < 0 → bil g v w = 0 → w ≠ 0 → 0 < bil g w w

/-- Minimum of p·v on future cone at t·v = 1, where t is temporal.
Equivalently smaller root s of bil g⁻¹ (p-s•t) (p-s•t) = 0. -/
def minSpeed (g : Mat n n) (t p : V n) : ℝ :=
  (bil g⁻¹ p t + Real.sqrt ((bil g⁻¹ p t)^2 - bil g⁻¹ t t * bil g⁻¹ p p)) / bil g⁻¹ t t

def maxSpeed (g : Mat n n) (t p : V n) : ℝ := -minSpeed g t (-p)

/-- Unique minimizer (use when p not collinear t). -/
def minVel (g : Mat n n) (t p : V n) : V n :=
  let N := g⁻¹ *ᵥ (p - minSpeed g t p • t)
  (t ⬝ᵥ N)⁻¹ • N

def maxVel (g : Mat n n) (t p : V n) : V n := minVel g t (-p)

/-- Flat Minkowski metric (time first; spacetime dimension n). -/
def eta (n : ℕ) : Mat n n :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

/-- Raw data for a time-oriented Lorentz metric at a point. See `Cone.Good`. -/
@[ext]
structure Cone (n : ℕ) where
  g : Mat n n
  /-- Future timelike -/
  time : V n → Prop
deriving Inhabited

namespace Cone

variable (c : Cone n)

/-- Negative on (nonempty) future timelike cone; positive on perpendiculars.
On timelike vectors, future orientation consistent. -/
structure Good : Prop extends Lorentz c.g where
  exists_time : ∃ v, c.time v
  time_iff : ∀ {u v}, c.time u → (c.time v ↔ bil c.g v v < 0 ∧ bil c.g u v < 0)

/-- Closed future causal cone, including zero. -/
def causal (v : V n) : Prop := bil c.g v v ≤ 0 ∧ ∀ u, c.time u → bil c.g u v ≤ 0

/-- Covector strictly positive on the nonzero future causal cone. -/
def temporal (p : V n) : Prop := ∀ v, c.causal v → v ≠ 0 → 0 < p ⬝ᵥ v

/-- Covector nonnegative on the future causal cone. -/
def mono (p : V n) : Prop := ∀ v, c.causal v → 0 ≤ p ⬝ᵥ v

/-- Reverse time orientation. -/
def reverse : Cone n := ⟨c.g, fun v ↦ c.time (-v)⟩

/-- Positive scalar multiple, same orientation. -/
def scale (r : ℝ) : Cone n := ⟨r • c.g, c.time⟩

/-- Pull back a time-oriented metric. -/
def pull (A : Mat n m) : Cone m :=
  ⟨SmoothBranching.pull c.g A, fun v ↦ c.time (A *ᵥ v)⟩

/-- Orient by declaring `u` future timelike. -/
def ofTime (g : Mat n n) (u : V n) : Cone n :=
  ⟨g, fun v ↦ bil g v v < 0 ∧ bil g u v < 0⟩

/-- Orient by a temporal covector (`bil g⁻¹ p p < 0`). -/
def ofTemporal (g : Mat n n) (p : V n) : Cone n :=
  ⟨g, fun v ↦ bil g v v < 0 ∧ 0 < p ⬝ᵥ v⟩

/-- Orient using the first coordinate as time (`g⁻¹ 0 0 < 0`). -/
def ofSlice [NeZero n] (g : Mat n n) : Cone n :=
  ⟨g, fun v ↦ bil g v v < 0 ∧ 0 < v 0⟩

def minkowski (n : ℕ) [NeZero n] : Cone n := ofSlice (eta n)

/-- Future unit normal for spacelike `A`. -/
def normal (c : Cone (m + 1)) (A : Mat (m+1) m) : V (m+1) :=
  Classical.epsilon fun v ↦ c.time v ∧ bil c.g v v = -1 ∧ Aᵀ *ᵥ (c.g *ᵥ v) = 0

/-- On Good cones this is just convergence of the metric + the choice of orientation.
Bad cones isolated; Good is clopen. -/
instance : TopologicalSpace (Cone n) :=
  TopologicalSpace.generateFrom {s |
    (∃ t, IsOpen t ∧ s = g ⁻¹' t) ∨
    (∃ v, s = {c | c.time v}) ∨
    s = {c | c.Good} ∨
    (∃ c, ¬ c.Good ∧ s = {c})}

end Cone

/-- Lorentzian signature with spacelike time slices. -/
structure Sliced [NeZero n] (g : Mat n n) : Prop extends Lorentz g where
  inv_neg : g⁻¹ 0 0 < 0

def sliceMetric (g : Mat (m+1) (m+1)) : Mat m m :=
  g.submatrix Fin.succ Fin.succ

def sliceNormal [NeZero n] (g : Mat n n) : V n :=
  -(√(-g⁻¹ 0 0))⁻¹ • g⁻¹.col 0

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
