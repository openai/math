module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs

/-!
# Transport conventions (V A5)

Work with `Wave.LinearEq`: scalar principal coefficients and matrix lower
terms. We use Weyl quantization with Hamiltonians `ham` equal to **minus** the
temporal frequency. Sign true is future-directed covector; `traj` for both
signs evolves with coordinate time. `transport` is the cocycle on displacement
amplitudes written as spatial half-densities. Sobolev levels conjugate it by
frequency weights.

Motivation for `gen`: on a local branch of a transported phase, write ζ
for the null phase gradient, v = ℓ ζ. For displacement WKB amplitude
the transport equation along a ray, parameter t, has generator

    (b·ζ − ℓ:∂ζ)/(2v⁰).

For amplitude times the square root of spatial Jacobian, add half the
divergence of `v/v⁰`, i.e. `(div v − dv⁰/dt)/(2v⁰)`. Thus the formula
for `gen`, using `dζ/dt = −(∂ℓ)(ζ,ζ)/(2v⁰)`. We get this same generator
by PDO calculations globally.

See `Metric` for the correspondence
with temporal metrics.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Ray (Phase)
open scoped Matrix.Norms.Elementwise

variable {ι : Type}

/-- Wave principal coefficients from a temporal metric. -/
def wpOf (g : Mat 4) : WP :=
  (fun i j => -(g.inv i.succ j.succ) / g.inv 0 0, g.shift)

/-- Coefficient matrix of second partials in LHS wave equation. -/
def WP.ell (q : WP) : Mat 4 :=
  Fin.cons (X.cons 1 (-q.d)) (fun i => X.cons (-q.d i) (-q.c i))

/-- Metric normalized to unit lapse, corresponding to the principal symbol. -/
def WP.metric (q : WP) : Mat 4 := -q.ell.inv

/-- Lower matrix b in direction a (RHS first order terms). -/
def Coeff.b (l : Coeff ι) (a : Fin 4) : Matrix ι ι ℝ :=
  Matrix.of (l.low (some a))

def sign (e : Bool) : ℝ := if e then 1 else -1

/-- The Hamiltonian at given principal coefficients. -/
def root (q : WP) (e : Bool) (ξ : X 3) : ℝ :=
  sign e * Real.sqrt (q.quad ξ) - q.d ⬝ᵥ ξ

/-- Characteristic covector from its spatial part and sign. -/
def cov (q : WP) (e : Bool) (ξ : X 3) : X 4 :=
  X.cons (-root q e ξ) ξ

variable (q : X 4 → WP) (L : LinearEq ι)

def LinearEq.prin (L : LinearEq ι) : X 4 → WP := fun x => (L x).p

def ham (e : Bool) (t : ℝ) (z : Phase 3) : ℝ :=
  root (q (Ray.event t z)) e z.2

/-- Hamiltonian trajectory on spatial phase space. -/
def traj (e : Bool) (s t : ℝ) (z : Phase 3) : Phase 3 :=
  Ode.flow (fun r => Ray.hamil (ham q e r)) s t z

def ellDer (a : Fin 4) : X 4 → Mat 4 := pd a (fun x => (q x).ell)

/-- Time derivative of component X⁰ along a ray; X := ell ζ. -/
def speedDer (x ζ : X 4) : ℝ :=
  let v := (q x).ell.mv ζ
  (∑ a : Fin 4,
    (v a * (ellDer q a x).mv ζ 0 -
      (q x).ell 0 a * (ellDer q a x).bil ζ ζ / 2)) / v 0

variable [Fintype ι] [DecidableEq ι]

/-- Transport generator per unit time along the cotangent flow.
Formula equivalently
`(div(ell)·ζ + b·ζ − dX⁰/dt)/(2 X⁰)`. -/
def gen (x ζ : X 4) : Matrix ι ι ℝ :=
  let v := (L x).p.ell.mv ζ
  let dv := ∑ a, (ellDer L.prin a x).mv ζ a
  (2 * v 0)⁻¹ • ((dv - speedDer L.prin x ζ) • (1 : Matrix ι ι ℝ) +
    ∑ a, ζ a • (L x).b a)

/-- The transport generator in terms of time and spatial phase space. -/
def bmat (e : Bool) (t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  let x := Ray.event t z
  gen L x (cov (L x).p e z.2)

/-- Displacement transport on spatial half-densities. -/
def transport (e : Bool) (s t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  Ode.flow (fun r U => bmat L e r (traj L.prin e s r z) * U) s t 1

/-- Transport with frequency weights, for state Sobolev level j. -/
def weightedTransport (e : Bool) (j : ℝ) (s t : ℝ) (z : Phase 3) : Matrix ι ι ℝ :=
  ((Ray.freq (traj L.prin e s t z) / Ray.freq z) ^ j) • transport L e s t z

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
