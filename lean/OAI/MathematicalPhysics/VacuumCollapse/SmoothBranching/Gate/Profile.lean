module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Prolong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Periodic profile and bulk estimate: interface

The all-orders regularity mechanism at the neutral pin. For the role in the
manuscript see Aj2.1 (closed case), Ic2 (creased case); for the physical-space
approach here, `Gate.Bulk`
(wave stress estimates).

A coefficient triple `(g, dg, A)` for a linear wave system stores the
**contravariant** principal matrix, its first derivatives, and the linear
right-hand side acting on value and gradient. The reference triple is periodic,
and satisfies a Lyapunov test on just one ray, the pin. We prove a pointwise
energy-divergence estimate with strict damping near this periodic reference, at
every prolongation order. Constants and closeness threshold can depend on order.
There is no smallness condition on high derivatives of the coefficients / operator
in this bulk estimate: commutator remainders are treated as errors.

## Relation to manuscript hypotheses

* `Pin`: compare Aj1.1–2; in the limit station of Aj, take for k the conormal
  from their normalized height near the pin, where the height rate vanishes
  to first order. Equivalently, periodicity of the Hamilton lift of the
  closed ray follows directly from neutrality (Hb1.1); likewise for Ic2.
  The `velocity` and `ham` equations are Hamilton's equations
  reparametrized by time, and conformally invariant on the null set, so
  unaffected by removing scale drift. The attraction condition on the closed
  region of the estimate is discussed with `Escape`.
* `Damping`: a Lyapunov test encoding the strict transport decay used in
  Aj2.1/Ic2. More generally we use this test at multiple rays when constructing
  the auxiliary expansion, including non-neutral rays. For each periodic ray,
  let a be minus the Floquet exponent of the future null covector: for a
  neutral ray a=0. Let k be the periodic choice of null covector and
  h = (g k)₀ > 0, d = (∂ᵢ gⁱʲ) kⱼ. The test asks
  that B be a Lyapunov norm squared for
  v' = (A(0,k⊗v) + d v)/(2h) - (m+1/2) a v,
  i.e. standard wave subprincipal transport with frequency weight to the
  power m+1/2. See also `Gate.Stress`. A periodic norm exists whenever
  the monodromy has spectral radius strictly below one: integrate the
  squared norm of the transport from each phase over all positive times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Function
open scoped Matrix Matrix.Norms.Elementwise

sb_fix_matrix

abbrev Coeff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Mat 4 4 × (Fin 4 → Mat 4 4) × (Jet1 E →L[ℝ] E)

/-- Periodic null ray and periodic covector. To get the true Hamilton lift
(as a function of coordinate time) use exp(-a t) • k(t). -/
structure Hamilton (P : ℝ) (g : V 4 → Mat 4 4) (dg : V 4 → Fin 4 → Mat 4 4)
    (γ k : ℝ → V 4) (a : ℝ) : Prop where
  smooth : ContDiff ℝ 1 γ
  smooth_k : ContDiff ℝ 1 k
  shift : ∀ t, γ (t + P) = γ t + tx P 0
  periodic_k : Periodic k P
  time : ∀ t, γ t 0 = t
  null : ∀ t, bil (g (γ t)) (k t) (k t) = 0
  future : ∀ t, 0 < (g (γ t) *ᵥ k t) 0
  velocity : ∀ t, g (γ t) *ᵥ k t = (g (γ t) *ᵥ k t) 0 • deriv γ t
  ham : ∀ t i, deriv k t i =
    -bil (dg (γ t) i) (k t) (k t) / (2 * (g (γ t) *ᵥ k t) 0) + a * k t i

/-- Geometry and trapping hypothesis at the reference coefficients. -/
structure Pin (R : Region) (g : V 4 → Mat 4 4) (dg : V 4 → Fin 4 → Mat 4 4)
    (γ k : ℝ → V 4) : Prop extends Hamilton R.period g dg γ k 0 where
  mem : ∀ t, γ t ∈ R.K
  attracts : Attracts R (fun x => (waveCone (g x)).causal) γ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lyapunov test for wave transport on a periodic null ray, to prolongation order m
(energy on m+1 derivatives). k is the periodic choice of null covector with frequency
rate −a; cf. Hamilton. -/
def Damping (P : ℝ) (p : V 4 → Coeff E) (γ k : ℝ → V 4) (a : ℝ) (m : ℕ) : Prop :=
  ∃ B : ℝ → Fiber E,
    ContDiff ℝ 1 B ∧ Periodic B P ∧ (∀ t, PosFiber (B t)) ∧
    ∀ t v, v ≠ 0 →
      let q := p (γ t)
      let h := (q.1 *ᵥ k t) 0
      let d := ∑ i, (q.2.1 i *ᵥ k t) i
      deriv B t v v + (d / h - (2 * m + 1) * a) * B t v v
        + B t v (q.2.2 (pureJet (k t) v)) / h < 0

theorem Damping.mono {P : ℝ} {p : V 4 → Coeff E} {γ k : ℝ → V 4} {a : ℝ} {m n : ℕ}
    (hd : Damping P p γ k a m) (ha : (m : ℝ) * a ≤ n * a) : Damping P p γ k a n := by
  obtain ⟨B, h1, h2, h3, h⟩ := hd
  refine ⟨B, h1, h2, h3, ?_⟩
  intro t v hv
  apply lt_of_le_of_lt _ (h t v hv)
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (by linarith) _) ((h3 t).pos v hv).le) _) _

/-- Reference satisfying pin and damping hypotheses. -/
structure Profile (R : Region) (p : V 4 → Coeff E) : Prop where
  cont : ContinuousOn p R.K
  periodic : Periodic p R.step
  good : ∀ x ∈ R.K, GoodWave (p x).1
  smooth : ContDiff ℝ 1 (fun x => (p x).1)
  grad_eq : ∀ x, grad (fun y => (p y).1) x = (p x).2.1
  pin : ∃ γ k, Pin R (fun x => (p x).1) (fun x => (p x).2.1) γ k ∧ Damping R.period p γ k 0 0

variable {m : ℕ}

def towerJet (U : Word m → V 4 → E) (x : V 4) (i : Word m) : Jet1 E :=
  (U i x, grad (U i) x)

/-- Error in wave system after accounting for the top-order commutator. -/
def towerErr (g : V 4 → Mat 4 4) (A : Jet1 E →L[ℝ] E)
    (U : Word m → V 4 → E) (x : V 4) (i : Word m) : E :=
  wavePrincipal (g x) (U i) x - A (towerJet U x i)
    + slot (grad g x) (fun j => grad (U j) x) i

/-- Contract, proved as `makeBulk`. -/
class BulkAPI : Prop where
  /-- Uniform choice of current over a compact range of coefficients. It always has
  a coarse divergence estimate, and when sufficiently close to the profile, has
  strictly negative bulk up to squared error. -/
  bulk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Region} {p : V 4 → Coeff E} (hp : Profile R p)
      (m : ℕ) {C : Set (Coeff E)} (hC : IsCompact C) (hg : ∀ q ∈ C, GoodWave q.1) :
      ∃ (K δ ε : ℝ)
        (J : (V 4 → Mat 4 4) → (Word m → V 4 → E) → V 4 → V 4),
        0 < K ∧ 0 < δ ∧ 0 < ε ∧
        ∀ {g : V 4 → Mat 4 4} {A : Jet1 E →L[ℝ] E} {U : Word m → V 4 → E} {x : V 4},
          x ∈ R.K →
          (g x, grad g x, A) ∈ C →
          ContDiffAt ℝ 1 g x →
          (∀ i, ContDiffAt ℝ 2 (U i) x) →
          Stencil (fun i => grad (U i) x) →
          CurrentBounds K δ (dist (g x, grad g x, A) (p x) ≤ ε)
            ‖towerJet U x‖ ‖towerErr g A U x‖ (J g U) x ∧
          (waveCone (g x)).causal (J g U x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
