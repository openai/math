module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.BulkForms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryBiPer
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Exterior damping for the auxiliary expansion

We vary the auxiliary extension argument (Ai2.1). As there, the goal
is to use finite-order stability at the expanding station for an
inhomogeneous problem; for instance, coping with slow ticket changes.

Here we are free to thin the post collar: we need equations on some
fixed open neighborhood of the closed pre region K (and likewise
in the creased version with annular core). We don't need to stabilize
an arbitrarily prescribed larger station domain with the allocator
active as in Ai. **This file is not about producing or calibrating the
station!**

In our approach to stability ('bulk'), strict damping on K survives
on such an open collar automatically. But cutting the physical-space
estimate off at a second 'gate' wouldn't necessarily work: in parts
of the post collar there may be no convenient spacelike outflow. For
both stability and ease of the Cauchy problem, we'd like a wave
problem extended to a torus *with* strict energy dissipation globally,
despite having no control on what happens off K (geometry, trapping).
The trick is an artificial damping term, constructed after choosing
a twist for the stress multiplier. The only additional geometry
requirement will be `Ramps`, which in particular does not ask for
anything like outflow off K.

This file gives the interface as well as some basic definitions;
see `Gate.StressProof` for implementation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set Filter PDE
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatially periodic current law giving strict energy damping at and near
the reference coefficients. `U` stands for the prolonged fields; `towerErr`
is the error after accounting for the linearized source and top commutator
(commutator remainders treated as errors). -/
def Stable (p : V 4 → Coeff E) (m : ℕ) : Prop :=
  ∃ (K δ ε : ℝ) (J : V 4 → Mat 4 4 → (Word m → Jet1 E) → V 4),
    0 < K ∧ 0 < δ ∧ 0 < ε ∧ PerOn univ J ∧
    ∀ {g : V 4 → Mat 4 4} {A : Jet1 E →L[ℝ] E}
      {U : Word m → V 4 → E} {x : V 4},
      GoodWave (g x) →
      dist (g x, grad g x, A) (p x) < ε →
      ContDiffAt ℝ 1 g x →
      (∀ i, ContDiffAt ℝ 2 (U i) x) →
      Stencil (fun i => grad (U i) x) →
      CurrentBounds K δ True ‖towerJet U x‖ ‖towerErr g A U x‖
        (fun y => J y (g y) (towerJet U y)) x

/-- Damping the equation using exactly the observable testing the source in
the twisted bulk, i.e., subtracting σ times the twisted normal derivative. -/
def dampCoeff (b σ : ℝ) (q : Coeff E) : Coeff E :=
  (q.1, q.2.1, q.2.2 - σ • damp b q.1)

lemma continuous_damp (b : ℝ) :
    Continuous (damp (E := E) b) :=
  (contDiff_damp (n := 1) b).continuous

lemma continuous_dampCoeff (b : ℝ) {X : Type*} [TopologicalSpace X]
    {σ : X → ℝ} (cσ : Continuous σ)
    {p : X → Coeff E} (cp : Continuous p) :
    Continuous (fun x => dampCoeff b (σ x) (p x)) :=
  cp.fst.prodMk (cp.snd.fst.prodMk
    (cp.snd.snd.sub (cσ.smul ((continuous_damp b).comp cp.fst))))

/-- Core K and ability to put two (in our application oppositely signed)
ramps on its exterior,
transitioning monotonically with respect to the slice normals, in arbitrarily
thin collars. For instance we can exhibit these for a periodic annulus
with C¹ boundaries
transverse to the slice normals. `g` is contravariant. -/
structure Ramps (P : ℝ) (K : Set (V 4)) (g : V 4 → Mat 4 4) : Prop where
  closed : IsClosed K
  periodic : Function.Periodic (fun x => x ∈ K) (tx P 0)
  fit : ∃ r < 1 / 2, ∀ x ∈ K, ‖sp x‖ ≤ r
  ramps : ∀ w : ℝ, 0 < w → ∃ χ : V 4 → ℝ,
    BiPer P χ ∧ ContDiff ℝ 1 χ ∧
    (∀ x ∈ K, χ x = 0) ∧ (∀ x, |χ x| ≤ 1) ∧
    (∀ x, 0 ≤ fderiv ℝ χ x (g x 0)) ∧
    (∀ x, ‖sp x‖ ≤ 1 / 2 → x ∉ Metric.thickening w K → |χ x| = 1)

class DampingAPI : Prop where
  /-- Modify the system strictly outside K so it becomes stable through
  any prescribed finite order (given a `Core` certificate to that order). -/
  exterior {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ} {K : Set (V 4)} {p : V 4 → Coeff E} {M : ℕ}
    (hP : 0 < P)
    (hp : BiPer P p) (cp : Continuous p) (hg : ∀ x, GoodWave (p x).1)
    (hR : Ramps P K (fun x => (p x).1))
    (hcore : ∀ m ≤ M, Core P K p m) :
    ∃ (b : ℝ) (σ : V 4 → ℝ) (w : ℝ), BiPer P σ ∧ ContDiff ℝ ∞ σ ∧
      0 < w ∧ (∀ x ∈ Metric.thickening w K, σ x = 0) ∧
      ∀ m ≤ M, Stable (fun x => dampCoeff b (σ x) (p x)) m

  /-- Ramps for an annulus, with strictly temporal inner boundary
  and (possibly null) outflow outer boundary. -/
  ramps_annulus {P r s : ℝ} {Γ : RadGraph} {g : V 4 → Mat 4 4}
    (hP : 0 < P) (hr : 0 < r) (hs : s < 1 / 2)
    (creg : Γ.Reg 1 univ)
    (periodic : Function.Periodic Γ.gap (tx P 0))
    (bounds : ∀ t v, rad v = 1 → Γ.r (t, v) ∈ Icc r s)
    (pg : BiPer P g) (cg : Continuous g) (sliced : ∀ x, Sliced (g x))
    (inflow : ∀ x, rad (sp x) = r →
      (Cone.ofSlice (g x)).temporal (grad (fun y => rad (sp y)) x))
    (outflow : Γ.Outflow g univ) :
    Ramps P {x | r ≤ rad (sp x) ∧ Γ.gap x ≤ 0} (fun x => (g x)⁻¹)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary
