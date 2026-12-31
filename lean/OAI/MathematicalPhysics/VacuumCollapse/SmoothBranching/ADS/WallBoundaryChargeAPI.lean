module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCharges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Conservation and action on charges

Geometry for ADb4.1. Charge covariance (after remarking by the small boosts).
Action on charge vectors and its linearization, for adjusting the charges
while tuning reversal.

See `ChargeVec`, `charge`, `charges` and `IsStress`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise

/-- Time and rotation components. -/
def ChargeVec.core (x : ChargeVec) := (x.1, x.2.1)

/-- Boost components. -/
def ChargeVec.tail (x : ChargeVec) := x.2.2

namespace Charge

/-- Boost parameters. -/
abbrev Knob := V 3 × V 3

/-- Actions on the cylinder (boosts) and charges. -/
structure Motion where
  boost : Knob → cyl → cyl
  act : Knob → ChargeVec →L[ℝ] ChargeVec
  /-- Action under time reversal and shift. -/
  flip : ℝ → ChargeVec → ChargeVec

namespace Motion

variable (d : Motion)

/-- Linearized action on charges at zero boost. -/
def lin := fderiv ℝ d.act 0

/-- Linearized boost response. The diagonal blocks are determined by spin,
off-diagonal by time charge. (Here we don't need the signs.) -/
def Response (w : Knob) (x : ChargeVec) : Prop :=
  ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧
    (d.lin w x).tail =
      ((a*x.1) • w.2 + b • crossProduct x.2.1 w.1,
       (-a*x.1) • w.1 + b • crossProduct x.2.1 w.2)

/-- A regular action. -/
structure Valid (d : Motion) (R : ℝ) : Prop where
  pos : 0 < R
  act_cd : ContDiffAt ℝ 2 d.act 0
  act_zero (x) : d.act 0 x = x
  core (w x) : x.tail = 0 → (d.lin w x).core = 0
  response : ∀ w x, d.Response w x
  boost_cd : CdOn ((flat 3 ×ᵐ flat 3) ×ᵐ cyl) cyl ∞
    (Function.uncurry d.boost) (Metric.ball 0 R ×ˢ univ)
  boost_zero : d.boost 0 = id
  warp (w : Knob) (hw : ‖w‖ < R) : ∃ z, IsWarp (d.boost w) z
  cancel (w : Knob) (hw : ‖w‖ < R) (q : cyl) :
    d.boost w (d.boost (-w) q) = q
  periodic (w : Knob) (hw : ‖w‖ < R) (q : cyl) :
    d.boost w (cylShift (2*π) q) = cylShift (2*π) (d.boost w q)
  charges_boost {M : Mfd 4} {W : Wall M} {U} (h : W.Good ∞ U)
    (t : ℝ) (hcov : ∀ q : cyl, |q.1 - t| ≤ 2 → q ∈ W.dom U)
    (w : Knob) (hw : ‖w‖ < R) :
    charges ((W.remark (d.boost w)).stress U) t = d.act w (charges (W.stress U) t)

  charges_flip {M : Mfd 4} {W : Wall M} {U} (h : W.Good ∞ U)
    (t : ℝ) (hcov : ∀ n, (t,n) ∈ W.dom U) :
    charges ((W.reverse.remark (cylShift t)).stress U) 0 = d.flip t (charges (W.stress U) t)
  flip_time (t x) : (d.flip t x).1 = x.1

end Motion

/-- Continuous tensor on a full cut. -/
def OnCut (τ : cyl → Mat 3 3) (t : ℝ) : Prop :=
  ∀ n, cyl.TensorAt 0 τ (t,n)

class API : Prop where
  ckv {τ t} (h : OnCut τ t) (x : ChargeVec) :
    charge τ t (ckv x) = x.pair (charges τ t)
  lip : ∃ C : ℝ, 0 < C ∧ ∀ {t τ σ}, OnCut τ t → OnCut σ t →
    ∀ E, (∀ n, ‖τ (t,n) - σ (t,n)‖ ≤ E) → ‖charges τ t - charges σ t‖ ≤ C * E
  conserve {k D τ} (h : IsStress k D τ) (hk : 1 ≤ k)
    {s t : ℝ} (hcov : ∀ q : cyl, q.1 ∈ uIcc s t → q ∈ D) :
    charges τ s = charges τ t
  motion : ∃ (d : Motion) (R : ℝ), d.Valid R

end Charge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
