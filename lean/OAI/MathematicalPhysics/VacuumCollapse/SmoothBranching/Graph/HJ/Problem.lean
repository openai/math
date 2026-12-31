module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Char
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed.Mixed

/-!
# Null graph construction: the HJ solver theorem

Think of the characteristic field `v` of a scaled Hamiltonian `H` as
a sequence of blocks going back to the infinite past. In the limit,
each block has a simple structure: triangular flow with linear fiber
dynamics. Under bunching estimates for this limiting model, barrier
hypotheses (including an "anchor"), and smoothing in the pin patch,
we solve

`∂ₜz(t,x) = H(t,x,z(t,x),τ ∂ₓz(t,x))`

on the whole half line (`x` in the open ball of radius 10). In the
application `x` lives in ambient angular space `ℝ³`, with the equation
on the unit sphere expressing nullity. Our angular extension and
support function have been scaled so the graph has height of order 1,
and the scale factor in front of the derivative is `τ`. The solution
has additional properties for proving finite past and retrieving
smoothness off the exceptional generator.

We follow the block graph transform strategy of Ac (also see
`lem:horizon-plaque`), with mixed endpoint maps to handle the
projection and derivative estimates. The limiting contact direction
may be neutral, so we don't have contraction on values. To bypass
the center selection in Ai, we combine the HJ height idea of Aj1,
a barrier using an anchored timelike path (cf. also Id), and the
slope bound from the transform. This is used to propagate a
zeroth-order estimate on the height.

The hypotheses below describe convergence to a *single* block model,
rather than a calendar of slowly changing comparison stations.
This is enough since only the anchor estimate needs to distinguish
splitting from tangency.

## Guide to the solver proof

Main ingredients, pointing either to the module or group under
`Graph/HJ`:

* `Sol`: solutions, comparison and barriers. The momentum of a
  section is the scaled spatial derivative of the height. If the
  section starts below the constant upper barrier and above an
  anchoring path and the constant lower barrier, we preserve these
  properties if we control slopes: in particular the lower bound is
  automatic near the pin by comparison to the path.
* `Mixed`: solving the angular projection problem on a block, by
  prescribing *final* angle and *initial* fiber (height, momentum).
  Implicit function theorem and stability near the limiting model.
* `Char`: characteristics. The contact condition propagates,
  giving an HJ solution (once we have regular sections).
* `Lift`: given an initial section, solve the consistency equation
  for mixed endpoints (implicit function theorem), thus obtaining
  evolved sections. Propagation of first and higher order estimates.
* `Iteration`: splicing blocks and taking the pullback limit. See
  `Output` there.
* `Step`: taking a step in the iteration.
* `Solver`: the full proof; obtain the mixed endpoint estimates for
  `Step` by perturbation/compactness.

## Guide to the hypotheses

Here's the motivating geometry for the hypotheses of this module.

Work with the Aj height Z for the limiting station (positive
in the pre region). Thus in this variable the support function at
zero angular slope has linear coefficient a ≤ 0, and strictly
negative quadratic coefficient near a = 0, including a whole tube
of the pin. For HJ we may strengthen to
a < 0 strictly off the pin. Indeed multiplying the height by a
factor exp(−εR) adds −εLR to a, where L is the generator field on
Z = 0 parametrized by expansion time. Take R as in Aj1 on a tube
containing a = 0, satisfying LR > 0 off the pin there. Take ε
small so as not to lose strictness outside this tube. Our HJ height
corresponds roughly to z = Z/δ, where δ(t) decays to zero to the
past arbitrarily slowly compared to the convergence to the
station, and becomes uniformly small as we improve the launch.
We can smooth, and use just an affine height matching z = ±1 very
closely. Then z = 1 is an upper barrier everywhere, and z = −1
is a lower barrier outside an arbitrarily small pin patch. For the
anchor think of a timelike test path through the slit at the pin in
split geometry (near z = 0 since we choose δ sufficiently slowly).

The scaled support functions limit on the sphere to

`H(t,x,z,p) = a(t,x) z − p(B(t,x))/τ`

where B is angular generator velocity. We use an ambient extension,
choosing B strictly expanding in the radial direction, and turning
off the transport far from the sphere (with a very negative). In
the model, the angular characteristic flow is independent of the
fiber. For any block let A be the derivative of the backward angular
flow, and m the contact factor (exp of the integral of a along the
characteristic). Then the derivative in the fiber is triangular

`[m, 0; O(τ), m Aᵀ]`.

Indeed z just scales by m; and p evolves by the adjoint variational
equation + scaling by a + an off-diagonal term τz ∂ₓa. For a long
fixed block, m‖A‖ʲ is very small for each j from 1 up to (desired
regularity order + spare). Near the repelling pin this is because
A contracts; near the sink the contact decay dominates; the transition
has bounded time. So by taking τ sufficiently small *after* the block
length, ‖fiber derivative‖ ‖A‖ʲ is small too if we allow one extra
power. This motivates our tests on model block maps below.

On a cap around the pin, we moreover have all-orders smoothness
(with at most subexponential growth of derivatives; cf. Aj).
Since ‖A‖ is small for endpoints in this cap, the bunching for j=1
persists at *all* orders there. These localized bounds suffice to get
angular smoothness on certain seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- Data for solving a sequence of ancient HJ problems.
The outer index is a launch parameter; seams refer to times `-k*T`. -/
structure Problem (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- Desired regularity. -/
  J : ℕ
  T : ℝ
  cap : Set X
  /-- Model characteristic field. -/
  model : ℝ × X × Fiber X → X × Fiber X
  τ : ℝ
  /-- Scaled Hamiltonians. -/
  H : ℕ → ℝ × X × Fiber X → ℝ

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

namespace Problem

variable (p : Problem X)
open Mixed ContinuousLinearMap

/-- Characteristics of the `i`th problem. -/
def v (i : ℕ) : ℝ × X × Fiber X → X × Fiber X :=
  char p.τ (p.H i)

/-- Block characteristics, with origin shifted to seam `k`. -/
def block (i k : ℕ) : ℝ × X × Fiber X → X × Fiber X :=
  shift (seam p.T k) (p.v i)

/-- Norm of the model backward angular derivative. The use of mixed
endpoints means that this is simply the x derivative of `mixX`. -/
def backNorm (x : X) (y : Fiber X) : ℝ :=
  ‖(fderiv ℝ (mixX p.model) (p.T, x, y)).comp ((inr ..).comp (inl ..))‖

/-- Norm of the model forward fiber derivative. -/
def fiberNorm (x : X) (y : Fiber X) : ℝ :=
  ‖(fderiv ℝ (mixY p.model) (p.T, x, y)).comp ((inr ..).comp (inr ..))‖

/-- Solver hypotheses. -/
structure Valid : Prop where
  one_le : 1 ≤ p.J
  pos : 0 < p.T
  compact : IsCompact p.cap
  small : ∀ x ∈ p.cap, ‖x‖ < 10

  /-- Includes positivity of τ and independence of momentum outside. -/
  reg : ∀ᶠ i in atTop, Reg p.τ (p.H i)
  cd : ∀ᶠ i in atTop, ContDiff ℝ (p.J + 1 : ℕ) (p.v i)
  /-- Height barriers and anchored path, for testing solutions of slope ≤ K. -/
  barriers : ∀ K : ℝ, 1 ≤ K → ∀ᶠ i in atTop,
    ∃ a, Barriers p.τ (p.H i) (Iic p.T) K a

  /-- Characteristic fields converge on compacts with improving launch,
  uniformly in the block index. -/
  tends : ∀ q, TendsCAt (p.J + 1 : ℕ) (atTop ×ˢ ⊤)
    (fun ik => p.block ik.1 ik.2) p.model q
  /-- And from the viewpoint of increasingly remote blocks, we see
  the same model. -/
  tail : ∀ᶠ i in atTop, ∀ q, TendsCAt (p.J + 1 : ℕ) atTop (p.block i) p.model q

  /-- Model complete, frozen outside, with invertible mixed projection
  and `mixX` independent of y. -/
  triangular : Model p.model
  /-- Finite bunching test on full blocks. -/
  bunch : ∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 1 →
    ∀ j ∈ Icc 1 (p.J + 1), p.fiberNorm x y * (2 * p.backNorm x y) ^ j < 1 / 4
  /-- Momentum component returns inside the unit ball. -/
  momentum : ∀ x, ‖x‖ ≤ 10 → ∀ y, ‖y‖ ≤ 1 →
    ‖(mixY p.model (p.T, x, y)).2‖ < 1

  /-- Backward cap invariance and contraction. -/
  pin : ∀ x ∈ p.cap, ∀ y, ‖y‖ ≤ 1 →
    mixX p.model (p.T, x, y) ∈ interior p.cap ∧ 2 * p.backNorm x y < 1

  /-- On the segment of each model characteristic ending in the cap:
  smooth with subexponentially growing jets as the block index goes
  to infinity (at fixed launch). -/
  gate : ∀ᶠ i in atTop, ∀ x ∈ p.cap, ∀ y, ‖y‖ ≤ 1 →
    ∀ t ∈ Icc 0 p.T, SlowCAt atTop (fun k : ℕ => (k : ℝ)) (p.block i)
      (t, (odeC p.model).flow 0 (mixX p.model (p.T, x, y), y) t)

end Problem

/-- Solver theorem interface; proof in `Solver`. -/
class Solver : Prop where
  solve {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {p : Problem X} (h : p.Valid) :
      ∃ R ≥ 1, ∀ᶠ i in atTop, ∃ u, Output p.τ (p.H i) p.J p.T p.cap R u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
