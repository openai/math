module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Screen frames and spin transport

Basic definitions.

For a spatial momentum `p`, the screen is represented by spatial vectors
annihilated by `p`. Correspondingly `wav G p` is the past-raising null covector
and `tang G p` is the future null tangent with time component one. We orient
screens by **momentum first** (which in Minkowski coordinates means
*minus* the direction of the outgoing ray, followed by the screen).

Spin transport along bicharacteristics moves pairs of screen vectors
by parallel transport followed by projection along the null tangent.
Positive turn from one frame to another means that the new first
vector turns from the first towards the second in the old frame.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin

set_option autoImplicit false

open Bichar
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Pointwise -/

/-- A pair of vectors. -/
abbrev Pair := Fin 2 → V 4

/-- Spatial representative. -/
def proj (G : Mat 4 4) (p : V 3) (v : V 4) : V 4 :=
  v - v 0 • tang G p

/-- Transverse vector, in its spatial representative. -/
structure Trans (p : V 3) (v : V 4) : Prop where
  time : v 0 = 0
  ker : p ⬝ᵥ sp v = 0

/-- Screen frame: orthonormal transverse pair. -/
structure Screen (G : Mat 4 4) (p : V 3) (e : Pair) : Prop where
  trans (i) : Trans p (e i)
  gram (i j) : bil G (e i) (e j) = if i = j then 1 else 0

/-- Signed volume with spatial momentum. -/
def vol (p : V 3) (x y : V 4) : ℝ :=
  (Matrix.of ![p, sp x, sp y]).det

/-- Positive screen frame. -/
structure Pos (G : Mat 4 4) (p : V 3) (e : Pair) : Prop extends Screen G p e where
  pos : 0 < vol p (e 0) (e 1)

def cis (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

def vec (e : Pair) (z : ℂ) : V 4 := z.re • e 0 + z.im • e 1

def coord (G : Mat 4 4) (e : Pair) (v : V 4) : ℂ :=
  ⟨bil G (e 0) v, bil G (e 1) v⟩

/-- Rotate, using a complex unit. -/
def rot (e : Pair) (z : ℂ) : Pair := ![vec e z, vec e (z * Complex.I)]

/-- Rotation between two frames. For positive screen frames, rotating `e`
by `ratio G e e'` gives `e'`. -/
def ratio (G : Mat 4 4) (e e' : Pair) : ℂ := coord G e (e' 0)

/-! ## Local frame -/

def normal (G : Mat 4 4) (x : V 4) : V 4 := (Real.sqrt (bil G x x))⁻¹ • x

/-- Gram–Schmidt on a transverse pair. -/
def gs (G : Mat 4 4) (x y : V 4) : Pair :=
  let u := normal G x
  ![u, normal G (y - bil G y u • u)]

def axis (k j : Fin 3) (p : V 3) : V 4 :=
  tx 0 (Pi.single j 1 - Pi.single k (p j / p k))

/-- Standard frame on the patch `p k ≠ 0`. -/
def std (k : Fin 3) (G : Mat 4 4) (p : V 3) : Pair :=
  gs G (axis k (k+1) p) (p k • axis k (k+2) p)

/-- Rate of turn of parallel transport relative to `std`, on `p k ≠ 0`.
Pair the first std vector with the covariant derivative of the second. -/
def turn (k : Fin 3) (g : Met) (z : V 4) (p : V 3) : ℝ :=
  let e := std k (g z) p
  let T := tang (g z) p
  let d := fderiv ℝ (fun y => std k y.1 y.2 1) (g z, p) (fderiv ℝ g z T, force g z p)
  bil (g z) (d + Coord.christApply g z T (e 1)) (e 0)

/-- Rate of turn as a function of the metric jet. -/
def turnJet (k : Fin 3) (G : Mat 4 4) (dG : V 4 →L[ℝ] Mat 4 4) (p : V 3) : ℝ :=
  turn k (fun y => G + dG y) 0 p

/-! ## Transport -/

def parCoeff (g : Met) (z : V 4) (p : V 3) : Mat 4 4 :=
  Matrix.of fun i j => -Coord.christApply g z (tang (g z) p) (Pi.single j 1) i

def system (g : Met) : ℝ × Phase × Mat 4 4 → Phase × Mat 4 4 :=
  fun (t, a, X) => (field g (t, a), parCoeff g (tx t a.1) a.2 * X)

def evolution (g : Met) : Evolution (Phase × Mat 4 4) :=
  ode {q | (q.1, q.2.1) ∈ domain g} (system g)

/-- Ordinary parallel transport matrix, along `ray g s a`, from time `s` to time `t`. -/
def par (g : Met) (s : ℝ) (a : Phase) (t : ℝ) : Mat 4 4 :=
  ((evolution g).flow s (a, 1) t).2

/-- Move a transverse vector (spatial representative). -/
def move (g : Met) (s : ℝ) (a : Phase) (t : ℝ) (v : V 4) : V 4 :=
  let b := ray g s a t
  proj (g (tx t b.1)) b.2 (par g s a t *ᵥ v)

/-- Move a screen frame. -/
def moved (g : Met) (s : ℝ) (a : Phase) (t : ℝ) (e : Pair) : Pair :=
  fun i => move g s a t (e i)

/-- Angle of screen transport on a patch. -/
def turnAngle (k : Fin 3) (g : Met) (s : ℝ) (a : Phase) (t : ℝ) : ℝ :=
  ∫ u in s..t, turn k g (tx u (ray g s a u).1) (ray g s a u).2

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin
