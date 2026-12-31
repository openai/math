module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark

/-!
# First variation of marked ray and rates

See V B2.1 (fixed-period differential of four invariants).
Here it is specified via a linearized ODE with two-point boundary conditions.
This makes it available even when not varying through periodic metrics.

VariationAPI proves:
* solvability, uniqueness of the output rates using just the periodic endpoint
  condition, and linearity of `linRates`;
* identification as actual secant limit in the jet-convergence formalism.

There's no need to construct Banach-spaces-of-metrics charts. Unlike an
estimate there in B2.1 in terms of a slice pair, the secant theorem
tests all two-jets of the metric difference quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

/-- External forcing in the linearized squad equation, from metric
perturbation h. -/
def forcing (g : GField) (m : Mark) (h : GField) (t : ℝ) : Squad :=
  deriv (fun s : ℝ => Squad.field (g + s • h) m.v t (m.a t)) 0

/-- Linearization at fixed metric; the input pair comprises
constant rate variations and a squad variation at time t. -/
def Squad.lin (g : GField) (m : Mark) (t : ℝ) : Rates × Squad →L[ℝ] Squad :=
  fderiv ℝ (fun p : Rates × Squad => Squad.field g p.1 t p.2) (m.v, m.a t)

/-- Solution d (rates, squad) of the normalized periodic
linearized system at m with right hand side q. Nothing specified
outside the first period interval. -/
structure Response (g : GField) (L : ℝ) (m : Mark) (q : ℝ → Squad)
    (d : Mark) : Prop where
  deriv : ∀ t ∈ Set.Icc 0 L, HasDerivWithinAt d.a
    (Squad.lin g m t (d.v, d.a t) + q t) (Set.Icc 0 L) t
  ends : d.a L = d.a 0
  norm_z : (d.z 0).2 0 = 0
  norm_slow : ∀ i, (d.slow i 0).1 i.succ = 0
  norm_angle : d.angle 0 = 0

instance : Nonempty Mark := ⟨⟨0, 0⟩⟩

/-- A choice of solution (junk if none). -/
def response (g : GField) (L : ℝ) (m : Mark) (q : ℝ → Squad) : Mark :=
  Classical.epsilon (Response g L m q)

/-- Differential of the four rates in the direction of the metric
variation h. -/
def linRates (g : GField) (L : ℝ) (m : Mark) (h : GField) : Rates :=
  (response g L m (forcing g m h)).v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
