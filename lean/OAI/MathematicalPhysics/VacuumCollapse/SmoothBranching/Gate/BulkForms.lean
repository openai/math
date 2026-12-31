module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Twist
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Bulk forms and auxiliary core

A shared criterion `Bulk.Strict` for a pointwise coercive multiplier,
expressed on the prolongation stencil. This strict algebraic condition
is open, and yields robust estimates for the current.

* For neutral smoothing, `BulkAPI.bulk` uses this mechanism at every
  order. A region there has a single trapped neutral ray.
* For constructing an auxiliary expansion, we use it up to finite order
  on a larger region ("core"), potentially with multiple rays, not
  necessarily neutral. For flexibility in exterior damping the current
  is allowed an arbitrary constant twist b (`Twist`).

See `Bulk` for proof that Hamilton, Damping and recurrence give the
strict condition (`Aux.CoreAPI`) and for deduction of `BulkAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function
open scoped Matrix Matrix.Norms.Elementwise

sb_fix_matrix

namespace Bulk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Unweighted prolonged flux. -/
def flux (b : ℝ) (g : Mat 4 4) (B : Fiber E) (w : Word m → Jet1 E) : V 4 :=
  ∑ i, stress g B (kick b (w i))

/-- Formal divergence of the flux, with y the error after prolongation. -/
def div (b : ℝ) (q : Coeff E) (B : Fiber E) (dB : Fin 4 → Fiber E)
    (w : Word m → Jet1 E) (y : Word m → E) : ℝ :=
  ∑ i, kickBulk b q.1 q.2.1 B dB (w i)
    (q.2.2 (w i) - slot q.2.1 (fun j => (w j).2) i + y i)

/-- Strict bulk negativity test. df is the differential of the log weight. -/
def Strict (b : ℝ) (q : Coeff E) (B : Fiber E) (dB : Fin 4 → Fiber E)
    (df : V 4 →L[ℝ] ℝ) (m : ℕ) : Prop :=
  ∀ w : Word m → Jet1 E, Stencil (fun i => (w i).2) → w ≠ 0 →
    div b q B dB w 0 + df (flux b q.1 B w) < 0

/-- Weighted current. -/
def current (b : ℝ) (B : V 4 → Fiber E) (f : V 4 → ℝ)
    (g : V 4 → Mat 4 4) (U : Word m → V 4 → E) (x : V 4) : V 4 :=
  Real.exp (f x) • flux b (g x) (B x) (towerJet U x)

end Bulk

namespace Auxiliary

/-- Fiber metric and a weight provably damping on the entire core region.
The metric can be chosen before the twist; the weight is chosen afterwards. -/
def Core (P : ℝ) (K : Set (V 4)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : V 4 → Coeff E) (m : ℕ) : Prop :=
  ∃ B : V 4 → Fiber E, Periodic B (tx P 0) ∧ ContDiff ℝ 1 B ∧ (∀ x, PosFiber (B x)) ∧
    ∀ b : ℝ, ∃ f : V 4 → ℝ, Periodic f (tx P 0) ∧ ContDiff ℝ 1 f ∧
      ∀ x ∈ K, Bulk.Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m

/-- Contract, proved as `makeCore`. -/
class CoreAPI : Prop where
  core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Region) (p : V 4 → Coeff E) (m : ℕ)
      (periodic : Periodic p R.step)
      (cont : ContinuousOn p R.K)
      (smooth : ContDiff ℝ 1 (fun x => (p x).1))
      (grad_eq : ∀ x, grad (fun y => (p y).1) x = (p x).2.1)
      (good : ∀ x ∈ R.K, GoodWave (p x).1)
      (rays : Set ((ℝ → V 4) × ℝ))
      (finite : rays.Finite) (nonempty : rays.Nonempty)
      (sep : ∀ r ∈ rays, ∀ s ∈ rays, r ≠ s → ∀ t, r.1 t ≠ s.1 t)
      (damp : ∀ r ∈ rays, ∃ k,
        Hamilton R.period (fun x => (p x).1) (fun x => (p x).2.1) r.1 k r.2 ∧
        Damping R.period p r.1 k r.2 m)
      (att : ∀ d : V 4 → ℝ, (∀ x, 0 ≤ d x) →
        (∀ r ∈ rays, ∀ x, d x ≤ dist x (r.1 (x 0))) →
        AttractsTo R (fun x => (waveCone (p x).1).causal) d) :
    Core R.period R.K p m

end Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
