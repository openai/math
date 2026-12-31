module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPen

/-!
# Tail positivity

This part abstracts out the effective equation for the temporal tail and
the positivity condition on its principal symbol.

* `Residual`: the unknown here is just a temporal tail of a top-order
  derivative. We specify its properties instead of how the frequencies are cut.
  In particular it is negligible in negative temporal order, automatically
  suppressing any polynomial range of temporal frequencies.
* `Polarity` allows proving vanishing of this tail by a positive
  commutator (`TailAPI`). As in the last part of ADS `yescape`, we need
  to handle the jump in the actual Hessian at the wall, using also the
  proposed extra margin in positivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra RM Years
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Request] [Design]
variable {I J : Type}

/-- A pencil for the positive commutator argument.

* `vac` is a self-adjoint order zero operator with stationary
  principal symbol `k`. `M` is Hermitian piecewise multiplication.
  These contribute to the principal symbol.
* `c`, `e` just parametrize an additional zeroth order term
  in the differentiated equation; `c` is an order zero operator
  and `e` is piecewise multiplication.

In the application, `I` is the set of state components and `J`
the set of phase components.
-/
structure Nib (I J : Type) where
  vac : COp I I
  k : FSym I I
  M : Bool → ESU → Matrix I I ℂ
  c : COp I J
  e : Bool → ESU → Matrix I J ℂ

namespace Nib
variable (B : Nib I J)

/-- Full principal symbol, at a site (using the selected side). -/
def symb (j : Site) (z : PS 4) :=
  j.s.inChart B.k z + B.M j.side (j.s.pt z.1)

def atSite (j : Site) (p : V 4) :=
  B.k j.pt (j.freq p) + B.M j.side j.pt

variable [Period]

/-- Order-zero Hessian part. -/
def A : COp I I :=
  B.vac + matrixOp (fun y => B.M (face y) y)

def skew : COp I I :=
  let r := matrixOp (fun y => B.e (face y) y) ⊚ B.c
  r - r†

variable [Fintype I]

/-- Explicit derivative term. -/
def Mt : COp I I :=
  matrixOp (fun y => Ederiv 0 (B.M (face y)) y)

/-- Expression after differentiating. -/
def right (z : CField I) : CField I :=
  B.A (frameOp 0 z) + B.skew z + ((D : ℂ) + 1) • B.Mt z

/-- Version with derivative moved through. -/
def left (z : CField I) : CField I :=
  frameOp 0 (B.A z) + B.skew z + (D : ℂ) • B.Mt z

end Nib

open Classical in
/-- Multiplication by the indicator of a time set (on the circle). -/
def gate [Moment] (S : Set ℝ) : COp I I :=
  scalarOp fun y => if foldTime y.1 ∈ S then 1 else 0

variable [Scene]

/-- Only finitely many derivatives costed. -/
structure LowCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (ESU → E)) : Prop where
  per : Ev (Per f)
  smooth : Ev (Cm ESU ∞ f)
  bound (l : List (Fin 4)) (hl : l.length ≤ 100) (y : Hy ESU) : ‖Ederivs l f y‖ ≲[coarse] 1

variable [Fintype I] [Fintype J]

structure Nib.OK (B : Hy (Nib I J)) : Prop where
  vac : Principal faint 1 0 B.vac B.k
  vac_dag : Ev (B.vac† = B.vac)
  conic : Ev (Conic B.k)
  stationary : Ev (∀ t u x p, B.k (t,x) p = B.k (u,x) p)
  M (b : Bool) : LowCoeff (B.M b)
  herm : Ev (∀ y, (B.M (face y) y)ᴴ = B.M (face y) y)
  Mt_dag : Ev (B.Mt† = B.Mt)
  c : Smooth coarse 1 0 B.c
  e (b : Bool) : LowCoeff (B.e b)

/-- Input vector is a bounded temporal tail; starts late enough.
The equation needs only hold modulo negligible errors on the stage. -/
structure Residual [Span] (B : Hy (Nib I J)) (z : Hy (CField I)) : Prop where
  swift (s : ℝ) : Ev (Fits (temp s) z)
  bound : OBall coarse 1 z 1
  high : RBall coarse.Little (temp (-1)) z 1
  early : Ev (gate (Set.Iic (-0.60 * L)) z = 0)
  base : Moot (gate stage (B.A z))
  right : Moot (gate stage (B.right z))
  left : Moot (gate stage (B.left z))

/-- Pointwise principal-symbol positivity. Using ordinary Euclidean pairing
on components and the max norm.

`deficit` bounds how much the form can fall short of our desired lower bound,
charging the size of the principal equation. `mismatch` will allow spending
a bit from a smaller budget to handle derivatives of patch cutoffs.
-/
structure Polarity [Span] (B : Hy (Nib I J)) (P : Hy Pen) : Prop where
  stitch (j : Hy Site) (hj : Ev j.active) : Stitch P j B.M
  deficit (j : Hy Site) (hj : Ev j.active)
      (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) (v : Hy (I → ℂ)) :
    max (P.margin j * N ^ (-kap / 500) * ‖v‖ ^ 2 -
      (star v ⬝ᵥ (blow (P.q j.s) (B.symb j) (j.x,p) *ᵥ v)).re) 0
    ≲[toll j] P.margin j * ‖v‖ * ‖B.atSite j p *ᵥ v‖
  mismatch (j : Hy Site) (hj : Ev j.active)
      (p : Hy (V 4)) (hp : Ev (tick p ≠ 0)) (v : Hy (I → ℂ)) :
    |P.diff j p| * ‖v‖ ≲[toll j] P.cash j * ‖B.atSite j p *ᵥ v‖

class TailAPI [Pace] : Prop where
  vanish [Span] [GoodSpan] {I J : Type} [Fintype I] [Fintype J]
      {B : Hy (Nib I J)} {P : Hy Pen} {z : Hy (CField I)} :
    Nib.OK B → Policy P → Polarity B P → Residual B z → Moot (gate target z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
