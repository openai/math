module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DualNumberCell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Cell.PivotAndLabelDisplacementEquation
import Mathlib.Tactic.LinearCombination

/-!
# The second-order stress identity

An algebraic calculation for the last cell in flag coordinates.
Paper III RF.e2 and RH.e3. We take a mixed coefficient in two wave
amplitudes (no factor of 1/2).

Taking curl in fast variables and solving for the slip velocity
in Eulerian coordinates of the parent gives a mean-flow correction
to the naive quadratic stress of the waves. This correction is easy
to miss: it involves the transported change of mean curl of second
order.

Here is a way to do it entirely in parcel coordinates. It gives at
once the correction and the identification with the equation solved
in the cell stack. We don't need to *solve* at the second harmonic:
only the probe average of the mixed term contributes.

Coordinates are ordered x, y, axis.

## Notation and proof

A wave is given in Lag variables `z`, plus a contour displacement `f`.
Write `w` for the parcel velocity obtained by conversion from Lag
variables, `b` for the retarded integral of its y-component, and
`U=w−v_y b` for the wave slip, with `v_y` denoting the y derivative
of the base shear `v` (which can also have an axial component).
Think of `f−b` as the
contour launch; we don't use the time equation for it here. Write `p` for the Gram-weighted
wave velocity (Gram taken at exit of shear). We superscript the
second wave with `*`, not a conjugate: all the waves here are real.
Write `〈 〉` for `mean` (average in x), `osc` for subtraction of
`avg` (average in x and y).

With `g` the pre-shear Gram and g v having zero axial component
on the active support,
let W be the x-component of g v_y. Write W' for its y
derivative (`edge`). Define the vector feedback with launch subtraction:

`a := v_{yy} (f f* − (f−b)(f*−b*))`  (called `head`),

and set the mixed parcel velocity

`w₂ := osc〈a〉 + ∂y 〈U b* + U* b + v_y b b*〉`.

This last term, a flux in y, is crucial. Indeed incompressibility
uses a (generally nonzero) mixed y-displacement `∂y〈b b*〉`, by expanding
the determinant (`volume` below). The x-mean of the x-momentum equation
checks the rest (`momentum`). There, all terms in the skew form cancel
by that same y-displacement, and using the flux and incompressibility
makes the plane curl of `p` appear; this is where we get `W'`.
The oscillatory y-momentum in x-mean can be absorbed in a pressure
potential.

Finally the stress sent back ("echo") comes from
`avg(v ⊙ w₂ + w ⊙ w*)`. Integrating by parts in y, terms involving
sample shifts cancel, leaving

`avg(U ⊙ U* + v ⊙ a)`.

This matches the plane-slip calculation (compare the energy
calculation (RH5)). See `EchoOK` and `Regular.echo_ok`.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Stress
open DifferentialLayer Matrix FirstVariation

/-- Algebraic setup for two-wave interaction in a plane shear. -/
structure Layer (A : Type) [CommRing A] where
  c : DifferentialLayer.Cell A
  F : DifferentialLayer.Defo A
  v : DifferentialLayer.Vec A
  /-- Average in x only. -/
  mean : A →+ A
  /-- Antiderivative on y signals. -/
  anti : A →+ A

/-- A wave in the shear, in lag variables. -/
structure Ray (A : Type) where
  /-- Velocity and pressure potential. -/
  z : DifferentialLayer.State A
  /-- Contour displacement (with launch data). -/
  f : A

namespace Layer

variable {A : Type} [CommRing A] (s : Layer A)

def dx := s.c.b 0
def dy := s.c.b 1
def g := DifferentialLayer.gram s.F
def B := DifferentialLayer.beta s.F
def R := s.c.frozen.km s.v
def H := s.Rᵀ * s.g * s.R

/-- x-slip of the base shear deformation per unit y; likewise axially `Ta`. -/
def T := s.dy (s.c.prim (s.v 0))
def Ta := s.dy (s.c.prim (s.v 2))
def slope := s.g *ᵥ (s.dy ∘ s.v)
def W := s.slope 0
def edge := s.dy s.W

/-- Algebraic identities required in the calculation. -/
structure Regular : Prop where
  laws : s.c.Laws
  noAxis (x) : s.c.b 2 x = 0
  dx_mean (x) : s.dx (s.mean x) = 0
  mean_dx (x) : s.mean (s.dx x) = 0
  mean_of {x} : s.dx x = 0 → s.mean x = x
  mean_mul {x} : s.dx x = 0 → ∀ y, s.mean (x * y) = x * s.mean y
  avg_mean (x) : s.c.avg (s.mean x) = s.c.avg x
  dy_mean : Function.Commute s.dy s.mean
  dt_mean : Function.Commute s.c.dt s.mean
  prim_mean : Function.Commute s.c.prim s.mean
  dx_anti (x) : s.dx (s.anti (s.mean x)) = 0
  dy_anti (x) : s.dy (s.anti (s.mean x)) = s.c.osc (s.mean x)
  avg_anti (x) : s.c.avg (s.anti (s.mean x)) = 0
  slow : s.c.parent s.F = s.F
  pure_y : s.v 1 = 0
  dx_v (i) : s.dx (s.v i) = 0
  avg_v (i) : s.c.avg (s.v i) = 0

variable (u r : Ray A)

/-- Wave slip relative to parent, evaluated at parcel positions. -/
def U := s.R *ᵥ u.z.1

def b := s.c.prim (u.z.1 1)
def launch := u.f - s.b u
def p := s.H *ᵥ u.z.1

/-- The shear curvature. -/
def curve := s.dy ∘ s.dy ∘ s.v

/-- The feedback term, with launch subtraction. -/
def head := (u.f * r.f - s.launch u * s.launch r) • s.curve

def flux (i : Fin 3) :=
  s.U u i * s.b r + s.U r i * s.b u + s.dy (s.v i) * (s.b u * s.b r)

/-- Velocity correction solving the probe-average mixed equation. -/
def second : DifferentialLayer.Vec A := fun i =>
  s.c.osc (s.mean (s.head u r i)) + s.dy (s.mean (s.flux u r i))

/-- Unaveraged wave stress with the mean-flow term `a`. -/
def profile := DifferentialLayer.odot (s.U u) (s.U r) + DifferentialLayer.odot s.v (s.head u r)

lemma conj_odot (F : DifferentialLayer.Mat3 A) (v w) :
    F * DifferentialLayer.odot v w * Fᵀ = DifferentialLayer.odot (F *ᵥ v) (F *ᵥ w) := by
  simp [DifferentialLayer.odot, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- Average and push through the entrance deformation. -/
def push (P : DifferentialLayer.Mat3 A) := s.F.1 * P.map s.c.avg * s.F.1ᵀ

variable [Algebra ℚ A]

/-- Wave parcel velocity. Its time primitive `h` is the displacement. -/
def w := (Cell.fromLag s.c s.F s.v u.z).1
def h := s.c.h (s.w u)

/-- Axial direction in kernel of curl form on support. -/
def Axial (x : DifferentialLayer.Vec A) : Prop := ∀ i j, s.B 2 i * x j = 0

/-- What we use of each interacting wave: incompressibility,
the contour relation for curl, and axial conditions.
Think of the last three as resulting when, on lines (through time
and y) supporting the wave, B has the axial direction in its kernel
and the shear slope is perpendicular (Gram sense) to the axis. -/
structure Sol : Prop where
  div : s.dx (u.z.1 0) + s.dy (u.z.1 1) = 0
  curl : s.dy (s.p u 0) - s.dx (s.p u 1) = -(s.edge * u.f)
  perp : s.p u 2 = 0
  axial : s.Axial (s.h u)
  slope : s.slope 2 * s.b u = 0
  slope' : s.dy (s.slope 2) * s.b u = 0

/-- Mixed coefficient of the momentum. -/
def cov : DifferentialLayer.Vec A :=
  s.c.fcLin s.g s.B (s.second u r)
  + (s.c.fcQuad s.g s.B (s.second u r) s.v + s.c.fcQuad s.g s.B (s.w u) (s.w r))
  + (s.c.fcQuad s.g s.B (s.w r) (s.w u) + s.c.fcQuad s.g s.B s.v (s.second u r))

/-- Velocity correction and its pressure potential. -/
def echo : DifferentialLayer.State A := (s.second u r, s.anti (s.mean (s.cov u r 1)))

/-- Output of mixed interaction `u` (seed), `r` (response lead). -/
structure EchoOK : Prop where
  quiet : s.mean ∘ (s.echo u r).1 = (s.echo u r).1 ∧
    s.mean (s.echo u r).2 = (s.echo u r).2
  noMean : s.c.avg ∘ (s.echo u r).1 = 0
  /-- Differentiate the first-variation equation in the second wave direction.
  In probe average the mixed equation so obtained holds.
  `m` (first momentum source) needn't solve the first-order equation here. -/
  solves (m : DifferentialLayer.Vec A) :
    let res := var (s.c.dual.lin (both s.F 0) (both s.v (s.w r)) 0 0 (both m 0)
      (both (Cell.fromLag s.c s.F s.v u.z) (s.echo u r)))
    s.mean ∘ res.1 = 0 ∧ s.mean res.2 = 0
  stress :
    var (s.c.dual.linStress (both s.F 0) (both s.v (s.w r)) 0 0
      (both (s.w u) (s.echo u r).1)) =
    s.push (s.profile u r)

end Layer

namespace Layer.Regular

variable {A : Type} [CommRing A] {s : Layer A} (l : s.Regular)
include l

/-! ## Base geometry -/

lemma dx_dy : Function.Commute s.dx s.dy := l.laws.bb 0 1
lemma prim_dx : Function.Commute s.c.prim s.dx := l.laws.prim_b 0
lemma prim_dy : Function.Commute s.c.prim s.dy := l.laws.prim_b 1
lemma dx_avg (x) : s.dx (s.c.avg x) = 0 := l.laws.b_avg 0 _
lemma avg_dy (x) : s.c.avg (s.dy x) = 0 := l.laws.avg_b 1 _
lemma mean_avg (x) : s.mean (s.c.avg x) = s.c.avg x := l.mean_of (l.dx_avg x)

lemma avg_F (i j) : s.c.avg (s.F.1 i j) = s.F.1 i j :=
  congrArg (fun F => F.1 i j) l.slow

lemma avg_g (i j) : s.c.avg (s.g i j) = s.g i j := by
  rw [g, ← l.slow]
  exact Cell.Laws.slow_gram_parent l.laws ..

lemma avg_B (i j) : s.c.avg (s.B i j) = s.B i j := by
  rw [B, ← l.slow]
  exact Cell.Laws.slow_beta_parent l.laws ..

lemma dx_g (i j) : s.dx (s.g i j) = 0 := l.laws.b_zero 0 (l.avg_g ..)
lemma dy_g (i j) : s.dy (s.g i j) = 0 := l.laws.b_zero 1 (l.avg_g ..)
lemma dx_B (i j) : s.dx (s.B i j) = 0 := l.laws.b_zero 0 (l.avg_B ..)

lemma dx_h {v : DifferentialLayer.Vec A} (hv : ∀ i, s.dx (v i) = 0) (i) : s.dx (s.c.h v i) = 0 := by
  rw [Cell.h, Function.comp_apply, ← l.prim_dx, hv, map_zero]

lemma dx_T : s.dx s.T = 0 := by
  rw [T, l.dx_dy]; exact (congrArg _ (l.dx_h l.dx_v 0)).trans (map_zero _)

lemma shear3 : s.R = !![1, s.T, 0; 0, 1, 0; 0, s.Ta, 1] := by
  ext i j
  change ((1 : DifferentialLayer.Mat3 A) i j + s.c.b j (s.c.prim (s.v i))) = _
  have e i : s.c.b 0 (s.c.prim (s.v i)) = 0 := l.dx_h l.dx_v i
  fin_cases i <;> fin_cases j <;>
    simp [one_apply, e, l.noAxis, l.pure_y, Ta, T, dy]

lemma det_unit : (s.c.frozen.km s.v).det = 1 := by
  change s.R.det = _
  simp [l.shear3, det_fin_three]

lemma U_one (u : Ray A) : s.U u 1 = u.z.1 1 := by
  simp [U, l.shear3, mulVec, dotProduct, Fin.sum_univ_three]

variable {u r : Ray A}

/-! ## The mixed velocity -/

lemma dx_second (i) : s.dx (s.second u r i) = 0 := by
  unfold second
  rw [map_add, l.dx_dy, l.dx_mean, map_zero, add_zero]
  rw [Cell.osc, map_sub, l.dx_mean, l.dx_avg, sub_self]

lemma avg_second (i) : s.c.avg (s.second u r i) = 0 := by
  rw [second, map_add, l.avg_dy, l.laws.avg_osc, zero_add]

/-- Its Y-displacement (fixed by incompressibility). -/
lemma displacement : s.c.h (s.second u r) 1 = s.dy (s.mean (s.b u * s.b r)) := by
  have step : s.flux u r 1 = s.c.dt (s.b u * s.b r) := by
    simp [flux, b, l.U_one, l.pure_y, l.laws.dt_prim]
    ring
  have ez : s.c.init (s.b u) = 0 := l.laws.init_prim _
  change s.c.prim (s.second u r 1) = _
  have eh : s.c.osc (s.mean (s.head u r 1)) =
    0 := by simp [Cell.osc, head, curve, l.pure_y]
  rw [second, eh, zero_add, l.prim_dy, l.prim_mean, step,
    l.laws.prim_dt, map_mul, ez, zero_mul, sub_zero]

/-- Terms of the mixed velocity after multiplying by the Gram matrix. -/
private lemma g_second (i) :
    (s.g *ᵥ s.second u r) i =
      s.c.osc (s.mean ((s.g *ᵥ s.head u r) i))
      + s.mean (s.dy ((s.g *ᵥ s.flux u r) i)) := by
  simp [mulVec, dotProduct, second, Cell.osc, l.dy_g, l.mean_mul (l.dx_g _ _),
    l.dy_mean _, mul_add, mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    l.laws.avg_mul_left (l.avg_g _ _)]

private lemma head_mul (i) :
    (s.g *ᵥ s.head u r) i =
      s.dy (s.slope i) * (s.b u * r.f + s.b r * u.f - s.b u * s.b r) := by
  have e j : s.head u r j =
      s.dy (s.dy (s.v j)) * (s.b u * r.f + s.b r * u.f - s.b u * s.b r) := by
    rw [head, Pi.smul_apply, smul_eq_mul, curve, Function.comp_apply, launch, launch, mul_comm]
    congr 1
    ring
  simp [mulVec, dotProduct, slope, l.dy_g, Finset.sum_mul, e, mul_assoc]

omit l in
private lemma flux_mul (i) :
    (s.g *ᵥ s.flux u r) i =
      s.b u * (s.g *ᵥ s.U r) i + s.b r * (s.g *ᵥ s.U u) i + s.slope i * (s.b u * s.b r) := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three, flux, slope, Function.comp_apply]
  ring

lemma mean_osc (x) : s.mean (s.c.osc x) = s.c.osc (s.mean x) := by
  simp [Cell.osc, l.avg_mean, l.mean_avg]

/-! ### The skew form in the plane -/

omit l in
lemma spin {x} (a : s.Axial x) :
    s.B *ᵥ x = ![s.B 0 1 * x 1, -(s.B 0 1 * x 0), 0] := by
  have diag i : s.B i i = 0 := by
    simp [B, DifferentialLayer.beta, mul_apply, mul_comm]
  have e : s.B = -(s.Bᵀ) := by simp [B, DifferentialLayer.beta]
  have skew i j : s.B i j = -s.B j i := congrArg (fun m => m i j) e
  funext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, diag, skew 1 0, skew 0 2, skew 1 2,
      show ∀ i j, s.B 2 i * x j = 0 from a]

/-! ### The individual waves -/

variable [Algebra ℚ A]

lemma w_eq (i) : s.w u i = s.U u i + s.dy (s.v i) * s.b u := by
  change s.U u i + (DifferentialLayer.jacobian s.c.b s.v *ᵥ s.c.h u.z.1) i = _
  unfold mulVec dotProduct
  rw [Fin.sum_univ_three]
  simp [DifferentialLayer.jacobian, show s.c.b 0 = s.dx from rfl, l.noAxis, l.dx_v]
  rfl

lemma h_one : s.h u 1 = s.b u := by
  simp [h, Cell.h, l.w_eq, l.pure_y, l.U_one, b]

/-- First-order incompressibility. -/
lemma incomp (hu : s.Sol u) :
    s.dx (s.h u 0) = s.T * s.dx (s.b u) - s.dy (s.b u) := by
  have lag := Cell.lag_identity s.c s.F s.v l.laws l.det_unit
  have step : s.h u 0 = s.c.prim (u.z.1 0) + s.T * s.b u := by
    have e : s.h u = s.R *ᵥ s.c.h u.z.1 := lag.displ u.z
    simp [e, l.shear3, mulVec, dotProduct, Fin.sum_univ_three, Cell.h, b]
  have d := eq_neg_of_add_eq_zero_left hu.div
  rw [step, map_add, DifferentialLayer.der_mul, l.dx_T, ← l.prim_dx, d, map_neg,
    l.prim_dy, ← b, zero_mul, zero_add, add_comm, ← sub_eq_add_neg]

/-! ## The momentum equation

Only the x-component has a nontrivial calculation. Terms from the
homotopy in the skew form cancel modulo x-derivatives by incompressibility.
Terms involving the wave velocity simplify to curl terms, also modulo
x-derivatives. Below we do both reductions together.
-/

private def half (s : Layer A) : A := (1 / 2 : ℚ) • s.B 0 1
private def shearTerm (s : Layer A) := s.T * s.W + s.slope 1

omit [Algebra ℚ A] in
private lemma dx_shearTerm : s.dx (shearTerm s) = 0 := by
  simp [shearTerm, W, slope, mulVec, dotProduct, l.dx_g, l.dx_T, l.dx_dy _, l.dx_v]

private lemma dx_half : s.dx (half s) = 0 := by
  rw [half, map_rat_smul, l.dx_B, smul_zero]

omit l in
private lemma half_add (s : Layer A) : half s + half s = s.B 0 1 := by
  rw [half, ← add_smul]
  norm_num

private lemma add_shear (i) :
    (s.g *ᵥ s.w r) i = (s.g *ᵥ s.U r) i + s.slope i * s.b r := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three, l.w_eq, slope, Function.comp_apply]
  ring

private lemma plane (hu : s.Sol u) :
    s.g *ᵥ s.U u = ![s.p u 0, s.p u 1 - s.T * s.p u 0, 0] := by
  have e : s.p u = s.Rᵀ *ᵥ s.g *ᵥ s.U u := by
    rw [p, H, U, ← mulVec_mulVec, ← mulVec_mulVec]
  have k := hu.perp
  rw [l.shear3] at e
  rw [e] at k ⊢
  generalize s.g *ᵥ s.U u = v at *
  simp [mulVec, dotProduct, Fin.sum_univ_three] at k
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, k]

/-- y momentum of a wave, with half-skew adjustment. -/
private def tailP (s : Layer A) (r : Ray A) :=
  s.p r 1 - half s * (s.h r 0 - s.T * s.b r)

/-- Start with just one of the two orders in the
wave-wave quadratic term. Collect coefficients of dx b
and dy b: these are nearly p_y and −p_x for the other wave. -/
private lemma quad_x (hu : s.Sol u) (hr : s.Sol r) :
    s.c.fcQuad s.g s.B (s.w u) (s.w r) 0 =
      s.dx (s.b u) * (tailP s r + shearTerm s * s.b r)
      - s.dy (s.b u) * (s.p r 0 + (s.W + half s) * s.b r) := by
  change (∑ i, s.dx (s.h u i) * ((s.g *ᵥ s.w r) i + (1 / 2 : ℚ) • (s.B *ᵥ s.h r) i)) = _
  simp [Fin.sum_univ_three, spin hr.axial, l.add_shear, l.plane hr, hr.slope, l.h_one,
    l.incomp hu, tailP, shearTerm, half, W]
  simp only [← smul_mul_assoc]
  ring

private lemma dx_tailP (hr : s.Sol r) :
    s.dx (tailP s r) = s.dy (s.p r 0) + s.edge * r.f + half s * s.dy (s.b r) := by
  rw [tailP, map_sub, DifferentialLayer.der_mul, l.dx_half,
    map_sub, DifferentialLayer.der_mul, l.dx_T, l.incomp hr]
  linear_combination - hr.curl

/-- So integrate by parts; use the curl relation.
On the left we have, besides `fcQuad`, a y flux,
a curvature term, a slope term and a skew term.
The right is an x derivative after symmetrization. -/
private lemma quad_cancel (hu : s.Sol u) (hr : s.Sol r) :
    s.c.fcQuad s.g s.B (s.w u) (s.w r) 0 + s.dy (s.b u * s.p r 0)
      + s.edge * (s.b u * r.f) + s.W * (s.dy (s.b u) * s.b r)
      + half s * s.dy (s.b u * s.b r) =
        s.dx (s.b u * tailP s r) + shearTerm s * (s.dx (s.b u) * s.b r) := by
  rw [l.quad_x hu hr, DifferentialLayer.der_mul,
    DifferentialLayer.der_mul, DifferentialLayer.der_mul, l.dx_tailP hr]
  ring

/-- Symmetrize. Between the flux, curvature, and slope
terms we get precisely the two parts of `second` before
averaging/projection; and from the skew term, its y-displacement
contribution. -/
private lemma pair_cancel (hu : s.Sol u) (hr : s.Sol r) :
    s.c.fcQuad s.g s.B (s.w u) (s.w r) 0 + s.c.fcQuad s.g s.B (s.w r) (s.w u) 0
    + (s.g *ᵥ s.head u r) 0 + s.dy ((s.g *ᵥ s.flux u r) 0)
    + s.B 0 1 * s.dy (s.b u * s.b r) =
      s.dx (s.b u * tailP s r + s.b r * tailP s u + shearTerm s * (s.b u * s.b r)) := by
  have h := l.quad_cancel hu hr
  have k := l.quad_cancel hr hu
  rw [mul_comm (s.b r) (s.b u)] at k
  rw [l.head_mul, flux_mul, l.plane hu, l.plane hr]
  simp only [cons_val_zero]
  rw [← W, map_add, map_add, DifferentialLayer.der_mul _ s.W, ← edge,
    ← half_add, map_add, map_add, DifferentialLayer.der_mul _ (shearTerm s), l.dx_shearTerm,
    DifferentialLayer.der_mul s.dx (s.b u) (s.b r)]
  rw [DifferentialLayer.der_mul s.dy (s.b u) (s.b r)] at h k ⊢
  linear_combination h + k

private lemma quad_x_quiet {v : DifferentialLayer.Vec A}
    (hv : ∀ i, s.dx (v i) = 0) (w : DifferentialLayer.Vec A) :
    s.c.fcQuad s.g s.B v w 0 = 0 :=
  Finset.sum_eq_zero (s := Finset.univ) fun i _ => mul_eq_zero_of_left (l.dx_h hv i) _

/-- Now average; read off the x-momentum. All that's left
is slow: it's from enforcing zero average in the feedback. -/
private lemma x_cov (hu : s.Sol u) (hr : s.Sol r)
    (ax : s.Axial (s.c.h (s.second u r))) :
    s.mean (s.cov u r 0) = -s.c.avg ((s.g *ᵥ s.head u r) 0) := by
  unfold cov
  simp only [Pi.add_apply, l.quad_x_quiet (fun i => l.dx_second i),
    l.quad_x_quiet l.dx_v, zero_add, add_zero, map_add]
  rw [Cell.fcLin, Pi.add_apply, l.g_second, spin ax, cons_val_zero, l.displacement,
    l.dy_mean, Cell.osc, l.avg_mean]
  have h := congrArg s.mean (l.pair_cancel hu hr)
  simp only [l.mean_dx, map_add, map_sub, l.mean_mul (l.dx_B 0 1), l.mean_avg,
    l.mean_of (l.dx_mean _)] at h ⊢
  linear_combination h

private lemma quad_noAxis (v w) : s.c.fcQuad s.g s.B v w 2 = 0 := by
  simp [Cell.fcQuad, mulVec, dotProduct, DifferentialLayer.jacobian, l.noAxis]

private lemma cov_noAxis (hu : s.Sol u) (hr : s.Sol r)
    (ax : s.Axial (s.c.h (s.second u r))) : s.cov u r 2 = 0 := by
  have head : (s.g *ᵥ s.head u r) 2 = 0 := by
    rw [l.head_mul, mul_sub, mul_add]
    simp only [← mul_assoc, hu.slope', hr.slope', zero_mul, add_zero, sub_self]
  have flux : (s.g *ᵥ s.flux u r) 2 = 0 := by
    rw [flux_mul, l.plane hu, l.plane hr, ← _root_.mul_assoc (s.slope 2), hu.slope]
    simp
  simp only [cov, Pi.add_apply, l.quad_noAxis,
    Cell.fcLin, l.g_second, head, flux, spin ax]
  simp [Cell.osc]

lemma momentum (hu : s.Sol u) (hr : s.Sol r)
    (ax : s.Axial (s.c.h (s.second u r))) (i) :
    s.mean (s.c.osc (s.cov u r i - s.c.b i (s.echo u r).2)) = 0 := by
  change s.mean (s.c.osc (_ - s.c.b i (s.anti (s.mean (s.cov u r 1))))) = 0
  rw [l.mean_osc, map_sub]
  fin_cases i
  · change s.c.osc (s.mean (s.cov u r 0) - s.mean (s.dx _)) = 0
    rw [l.mean_dx, sub_zero, l.x_cov hu hr ax, Cell.osc, map_neg,
      l.laws.avg_avg, sub_self]
  · change s.c.osc (s.mean (s.cov u r 1) - s.mean (s.dy _)) = 0
    rw [l.dy_anti, l.mean_osc, l.mean_of (l.dx_mean _)]
    simp [Cell.osc, l.laws.avg_avg]
  · simp [l.noAxis, l.cov_noAxis hu hr ax, Cell.osc]

end Layer.Regular

/-! ## Determinant

In the plane the determinant increment itself is the divergence of
a simple flux. We linearize this identity in the algebra.
-/

section Plane
variable {A : Type} [CommRing A] {c : DifferentialLayer.Cell A}

private lemma det_div (h : c.Laws) (hz : ∀ x, c.d 2 x = 0) (v : DifferentialLayer.Vec A) :
    let a := c.h v
    (c.km v).det =
      1 + c.d 0 (a 0 - c.d 1 (a 0) * a 1) + c.d 1 (a 1 + c.d 0 (a 0) * a 1) := by
  simp [det_fin_three, Cell.km, DifferentialLayer.jacobian, hz, h.dd 0 1 _]
  ring

private lemma lin_det_div (h : c.Laws) (hz : ∀ x, c.d 2 x = 0) (v w : DifferentialLayer.Vec A) :
    let a := c.h v
    let n := c.h w
    c.linDetRate v w =
      c.dt (c.d 0 (n 0 - (c.d 1 (n 0) * a 1 + c.d 1 (a 0) * n 1))
          + c.d 1 (n 1 + (c.d 0 (n 0) * a 1 + c.d 0 (a 0) * n 1))) := by
  have hz' : ∀ x, c.dual.d 2 x = 0 :=
    fun _ => stereo_ext (hz _) (hz _)
  calc
    _ = var (c.dual.detRate
      (both v w)) := by rw [Cell.var_detRate, base_both, var_both]
    _ = _ := by
      rw [← h.dual.dt_det, det_div h.dual hz']
      simp only [Cell.var_dual_dt, var_add,
        var_sub, Cell.var_dual_d, var_mul,
        var_one, zero_add]
      rfl

end Plane

namespace Layer.Regular

variable {A : Type} [CommRing A] [Algebra ℚ A] {s : Layer A} (l : s.Regular)
  {u r : Ray A}
include l

/-- The y-flux vanishes in x average. -/
private lemma mixed_flux (hu : s.Sol u) (hr : s.Sol r) :
    s.mean (s.c.h (s.second u r) 1
      + ((s.dx (s.c.h (s.second u r) 0) * s.c.h s.v 1
           + s.dx (s.h u 0) * s.h r 1)
        + (s.dx (s.h r 0) * s.h u 1
           + s.dx (s.c.h s.v 0) * s.c.h (s.second u r) 1))) = 0 := by
  have hv : s.c.h s.v 1 = 0 := by simp [Cell.h, l.pure_y]
  rw [hv, l.dx_h l.dx_v, mul_zero, zero_add, zero_mul, add_zero, l.displacement,
    l.dy_mean, map_add, l.mean_of (l.dx_mean _), ← map_add, l.incomp hu, l.incomp hr,
    l.h_one, l.h_one]
  apply Eq.trans _ (l.mean_dx (s.T * (s.b u * s.b r)))
  congr 1
  rw [DifferentialLayer.der_mul s.dy, DifferentialLayer.der_mul s.dx,
    l.dx_T, DifferentialLayer.der_mul s.dx]
  ring

lemma volume (hu : s.Sol u) (hr : s.Sol r) :
    s.mean (var (s.c.dual.frozen.linDetRate (both s.v (s.w r))
      (both (s.w u) (s.second u r)))) = 0 := by
  change s.mean (var (s.c.frozen.dual.linDetRate _ _)) = 0
  have hz : ∀ x, s.c.frozen.dual.d 2 x = 0 :=
    fun _ => stereo_ext (l.noAxis _) (l.noAxis _)
  have hd (x y : Tgt A) (hy : s.mean (var y) = 0) :
      s.mean (var (s.c.frozen.dual.dt (s.c.frozen.dual.d 0 x + s.c.frozen.dual.d 1 y))) = 0 := by
    change s.mean (s.c.dt (s.dx (var x) + s.dy (var y))) = 0
    rw [← l.dt_mean, map_add, l.mean_dx, ← l.dy_mean, hy, map_zero, zero_add, map_zero]
  rw [lin_det_div l.laws.frozen.dual hz]
  apply hd
  simp only [var_add, var_mul]
  exact l.mixed_flux hu hr

/-! ## Returned stress

Flux terms in the mixed velocity cancel exactly the terms in the
wave-wave stress involving shear sampled at displaced positions.
-/

private lemma wave_prod (i j) :
    DifferentialLayer.odot (s.w r) (s.w u) i j =
      DifferentialLayer.odot (s.U u) (s.U r) i j +
      (s.dy (s.v i) * s.flux u r j + s.dy (s.v j) * s.flux u r i) := by
  simp only [DifferentialLayer.odot, Matrix.add_apply, vecMulVec_apply, l.w_eq, flux]
  ring

section

omit [Algebra ℚ A]

private lemma avg_mean_mul (i) (x) :
    s.c.avg (s.v i * s.mean x) = s.c.avg (s.v i * x) := by
  rw [← l.mean_mul (l.dx_v i), l.avg_mean]

private lemma avg_v_osc (i) (x) :
    s.c.avg (s.v i * s.c.osc x) = s.c.avg (s.v i * x) := by
  rw [Cell.osc, mul_sub, map_sub, l.laws.avg_mul_avg, l.avg_v, zero_mul, sub_zero]

private lemma cross_prod (i j) :
    s.c.avg (s.v i * s.second u r j) =
      s.c.avg (s.v i * s.head u r j) -
        s.c.avg (s.dy (s.v i) * s.flux u r j) := by
  rw [second, mul_add, map_add, l.avg_v_osc, l.avg_mean_mul, l.dy_mean, l.avg_mean_mul,
    sub_eq_add_neg]
  congr 1
  apply eq_neg_of_add_eq_zero_right
  rw [← map_add, ← DifferentialLayer.der_mul, l.avg_dy]

end

private lemma stress_avg :
    (DifferentialLayer.odot (s.w r) (s.w u) + DifferentialLayer.odot s.v (s.second u r)).map s.c.avg =
      (s.profile u r).map s.c.avg := by
  ext i j
  simp only [Matrix.map_apply, profile, Matrix.add_apply, map_add, l.wave_prod]
  simp only [DifferentialLayer.odot, Matrix.add_apply, vecMulVec_apply, map_add]
  rw [mul_comm _ (s.v j), l.cross_prod, l.cross_prod, mul_comm (s.v j)]
  abel

omit [Algebra ℚ A] in
lemma push_avg (P : DifferentialLayer.Mat3 A) :
    s.F.1 * P.map s.c.avg * s.F.1ᵀ = (s.F.1 * P * s.F.1ᵀ).map s.c.avg := by
  ext
  simp only [Matrix.map_apply, mul_apply, map_sum, transpose_apply,
    l.laws.avg_mul _ (l.avg_F _ _), l.laws.avg_mul_left (l.avg_F _ _)]

omit [Algebra ℚ A] in
private lemma dual_slow :
    s.c.dual.parent (both s.F 0) = both s.F 0 := by
  apply stereo_ext
  · rw [Cell.base_parent, base_both, l.slow]
  · rw [Cell.var_parent, var_both, Cell.parent_zero]

lemma stress :
    var (s.c.dual.linStress (both s.F 0) (both s.v (s.w r)) 0 0
      (both (s.w u) (s.echo u r).1)) = s.push (s.profile u r) := by
  rw [push, ← l.stress_avg, l.push_avg]
  rw [Cell.linStress, Cell.fSlip, Cell.fSlip,
    Cell.fSlip, Cell.parent_zero, l.dual_slow,
    zero_add, Prod.fst_zero, zero_mulVec, zero_add]
  have map (M : DifferentialLayer.Mat3 (Tgt A)) :
    var (M.map s.c.dual.avg) = (var M).map s.c.avg := rfl
  rw [map]
  congr 1
  rw [mul_add, add_mul, conj_odot, conj_odot]
  simp [echo, DifferentialLayer.odot]
  abel

/-! ## Collect the mixed residual -/

omit l in
private lemma mixedFc (s : Layer A) (u r : Ray A) :
    var (s.c.dual.linFc (DifferentialLayer.gram (both s.F 0)) (DifferentialLayer.beta (both s.F 0))
      (both s.v (s.w r)) 0 0 (both (s.w u) (s.second u r))) = s.cov u r := by
  have hp (v w : DifferentialLayer.Vec A) : s.c.dual.h (both v w) = both (s.c.h v) (s.c.h w) := rfl
  have j (v w : DifferentialLayer.Vec A) :
      DifferentialLayer.jacobian s.c.dual.b (both v w) = both
        (DifferentialLayer.jacobian s.c.b v) (DifferentialLayer.jacobian s.c.b w) := rfl
  simp [cov, g, B, Cell.linFc, Cell.fc,
    Cell.fcLin, Cell.fcQuad,
    DifferentialLayer.gram, DifferentialLayer.beta, hp, j]

private lemma mixed (m : DifferentialLayer.Vec A) :
    var (s.c.dual.lin (both s.F 0) (both s.v (s.w r)) 0 0 (both m 0)
      (both (Cell.fromLag s.c s.F s.v u.z) (s.echo u r))) =
    s.c.frozen.pack (s.c.avg ∘ s.second u r) (s.cov u r)
      (var (s.c.dual.frozen.linDetRate (both s.v (s.w r)) (both (s.w u) (s.second u r))))
      (s.echo u r).2 := by
  rw [Cell.lin_inner, l.dual_slow]
  have h (v : DifferentialLayer.Vec (Tgt A)) : var v = var (v - both m 0) := by simp
  rw [← mixedFc, h]
  rfl

/-- Full interaction certificate. The extra axial hypothesis
is natural: for instance one can check separately that the
mixed correction, too, lives on lines where B has axial kernel. -/
theorem echo_ok (hu : s.Sol u) (hr : s.Sol r)
    (ax : s.Axial (s.c.h (s.second u r))) :
    s.EchoOK u r where
  quiet :=
    ⟨funext fun i => l.mean_of (l.dx_second i), l.mean_of (l.dx_anti _)⟩
  noMean := funext fun i => l.avg_second i
  solves m := by
    rw [l.mixed]
    constructor
    · funext i
      change s.mean (s.c.avg (s.second u r i) + s.c.osc
        (s.cov u r i - s.c.b i (s.echo u r).2)) = 0
      rw [l.avg_second, zero_add, l.momentum hu hr ax]
    · change s.mean (s.c.osc _ + s.c.avg (s.echo u r).2) = _
      rw [show s.c.avg (s.echo u r).2 = 0 from l.avg_anti _, add_zero, l.mean_osc,
        l.volume hu hr]
      simp [Cell.osc]
  stress := l.stress

end Layer.Regular
end PressureFeedback.Stress
end

end OAI.MathematicalPhysics.NavierStokes
