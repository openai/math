module

public import OAI.MathematicalPhysics.NewtonianGravity.RegDefs

/-!
# More definitions for binary regularization

`RegPoint.Contact`, `RegSys.phys`, `flowOrd`, `XK` (regularized vector field
in a chart), `Continues` (local analytic continuation of passage).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

/-- Contact of the i-th mode (for use on genuine regularized points). -/
def RegPoint.Contact (i : ι) (x : RegPoint ι Z) : Prop :=
  x.Has (some i) ∧ ¬x.Ordinary

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (R : RegSys ι d Z)

open Classical in
/-- Physical state. At a contact use zero for the missing pair momentum.
Of course this is discontinuous in the momentum variables. -/
def phys (x : RegPoint ι Z) : Z :=
  if h : ∃ i, x.Contact i then R.rest h.choose (x.read (some h.choose))
  else x.read none

variable [Fintype ι]

/-- Fixed physical time flow for use when both endpoints are ordinary, with domain
specified by `PassOrd`. -/
def flowOrd (t : ℝ) (z : Z) : Z := (R.flow (R.H z) t (R.ofOrd z)).read none

/-- Regularized vector field in a chart at fixed energy. Physical clock
derivative is `R.clock c z`. -/
def XK (c : Option ι) (h : ℝ) (z : Z) : Z :=
  R.pois (fderiv ℝ (R.K c h) z)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Local analytic continuation of `(F a).Pass h x y t`. The inputs of `f`:
system parameter `a`, energy `h`, regularized point `x`, and a free
regularized time parameter in the final chart `c` (base value `σ`).
Outputs: endpoint `y` and elapsed time `t`.

This also describes **all** nearby passages by passage uniqueness together with
`surj`, a local surjectivity property for the final clock value. -/
structure Continues (F : A → RegSys ι d Z) (a : A) (h : ℝ)
    (x y : RegPoint ι Z) (t : ℝ) (c : Option ι) (σ : ℝ)
    (f : (A × ℝ × RegPoint ι Z) × ℝ → RegPoint ι Z × ℝ) : Prop where
  analytic : AnalyticAt ℝ f ((a, h, x), σ)
  value : f ((a, h, x), σ) = (y, t)
  has : y.Has c
  deriv : HasDerivAt
    (fun u => ((f ((a, h, x), u)).1.read c, (f ((a, h, x), u)).2))
    ((F a).XK c h (y.read c), (F a).clock c (y.read c)) σ
  pass : ∀ᶠ p in 𝓝 ((a, h, x), σ), (F p.1.1).Good p.1.2.1 p.1.2.2 →
    (F p.1.1).Pass p.1.2.1 p.1.2.2 (f p).1 (f p).2
  surj : ∀ U ∈ 𝓝 σ, ∀ᶠ p in 𝓝 ((a, h, x), t), ∃ u ∈ U, (f (p.1, u)).2 = p.2

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
