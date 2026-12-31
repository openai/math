module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WaveQSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Realigning a wave equation

Change of coordinates for both linear and quasilinear symbols. For example,
as in V F1.1 and F3: let `φ` be a time-preserving chart mapping aligned (new) points to
Eulerian (old) ones. Set `v = u ∘ φ` componentwise (even for a metric unknown,
this is *not* tensor pullback). Want the equation on `v`.

Use the wave-residual convention, `∂₀²u - acc u`. Schematically, write it as

```
(A : Hess u) - lower(jet u)
```

with `A` the principal matrix `WP.ell` (time-time coefficient 1), `:` contraction,
and `jet` value plus gradient. Applying the chain rule to `u = v ∘ ψ`, with
`ψ = φ⁻¹`, gives the pulled coefficients:

```
A'      = J A Jᵀ                         (J the Jacobian of ψ)
lower'  = lower applied to (v, Jᵀ ∂v)
          - ∑ k, (A : Hess ψᵏ) ∂ₖv
```

Suppressing evaluations: given `x` in new coordinates, all old objects (including
`A` and the derivatives of `ψ`) at `φ x`, new ones at `x`. Thus in `A`, if it
depends on `u`, we feed `v x`. Time preservation at first order already puts
`A'` in the same normalization, even for nonsymmetric `A`.

Here we implement this as explicit jet algebra, so the actual inverse map is
not needed. See `Wave.PullFacts` for equality of residuals (and exact hypotheses),
`Wave.PullLinear` for the interaction with linearization.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

/-- Jacobian and its first derivatives. For equation pullback along φ,
take this jet on the **inverse** chart. -/
abbrev Change := Mat 4 × (Fin 4 → Mat 4)

def changeJet (ψ : X 4 → X 4) (y : X 4) : Change :=
  (jac ψ y, fun i => pd i (jac ψ) y)

/-- Time preserved at first derivative level (first row `(1,0,0,0)`). -/
def Change.time (c : Change) : Prop := c.1 0 = Mat.one 4 0

def Change.hess (c : Change) (k : Fin 4) : Mat 4 :=
  fun i j => c.2 i k j

/-- Inverse function rule. -/
def Change.invert (c : Change) : Change :=
  (c.1.inv, fun i k j => - ∑ a, c.1.inv k a * (c.hess a).pull c.1.inv i j)

/-- The inverse-chart jet from derivatives at x. -/
def invChange (φ : X 4 → X 4) (x : X 4) : Change :=
  (changeJet φ x).invert

/-- Principal coefficients under realignment (use inverse-chart jet as `c`). -/
def WP.pull (p : WP) (c : Change) : WP :=
  let m := p.ell.pull c.1.tp
  (fun i j => -m i.succ j.succ, fun i => -m 0 i.succ)

/-- Trace the inverse-chart Hessians against the principal matrix. -/
def Change.tr (c : Change) (p : WP) : X 4 :=
  fun k => ∑ i, ∑ j, p.ell i j * c.2 i k j

variable {ι P : Type}

/-- Pull linear coefficients (use inverse-chart jet as `c`). -/
def Coeff.pull [DecidableEq ι] (a : Coeff ι) (c : Change) : Coeff ι :=
  (a.p.pull c,
   fun s i j => match s with
   | none => a.low none i j
   | some k => (∑ z, c.1 k z * a.low (some z) i j) -
       if i = j then c.tr a.p k else 0)

/-- Pull a linear equation (`φ` time-preserving, new-to-old). -/
def LinearEq.align [DecidableEq ι] (L : LinearEq ι) (φ : X 4 → X 4) : LinearEq ι :=
  fun x => (L (φ x)).pull (invChange φ x)

/-- Transform a value+gradient jet by composition (the gradient is covariant). -/
def Change.grad {V : Type} [AddCommMonoid V] [Module ℝ V]
    (c : Change) (v : Option (Fin 4) → V) : Option (Fin 4) → V
  | none => v none
  | some i => ∑ k, c.1 k i • v (some k)

/-- Pull quasilinear symbol; adjoin the inverse-chart jet to its base parameters. -/
def QSym.pull (Q : QSym ι P) : QSym ι (P × Change) where
  wp pcv := (Q.wp (pcv.1.1, pcv.2)).pull pcv.1.2
  low pcv :=
    let p := pcv.1.1
    let c := pcv.1.2
    let v := pcv.2
    Q.low (p, c.grad v) - ∑ k, c.tr (Q.wp (p, v none)) k • v (some k)

/-- Pullback quasilinear equation by a chart preserving time. -/
def QSym.align (Q : QEq ι) (φ : X 4 → X 4) : QEq ι :=
  Q.pull.rebase fun x => (φ x, invChange φ x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
