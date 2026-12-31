module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Matter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.JOrder

/-!
# Correction steps at the wall and for the constraints

Contracts for the correction in ADS, exit launch theorem; also SB ADg2.

Here we trial the **whole** compact metric, on both sides in time of
launch. The center cap of the trial metric has no significance;
the vacuum constraints will only be requested starting at a seam (around
`rim`). In particular we are not solving the constraints across any
central pulse. We translate time to place the launch at t = 0.

* `Columns`: choice of directions in wall stress.
* `ColumnLaw`: testing linear constraint flux against Killing fields.
* `Obstruction`: the column directions are detected by the constraints
  at empty space. (This is an obstruction to solving with the columns
  prescribed, which we want: we use them as extra variables.)
* `WallPrep`: having solved some first orders of the expansion at the
  wall, complete it to all orders in a small way. Do it also allowing
  changes along the columns.
* `Anchor`: pertaining to such a family with column freedoms. Make
  a small correction solving the constraints from the seam out, while
  preserving compatibility at the wall.

With these and matter evolution we can turn a suitable linear perturbation
into a genuine knob.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Canvas Ultra Years
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

def zone (T : ℝ) : Set (V 4) :=
  {p | |p 0| < T ∧ χ p ≤ π / 2}

/-! ### Column tests and linear obstruction -/

abbrev Coeff := V 10

/-- Linear directions for changing the third-order wall coefficient. -/
class Columns where
  profile : Coeff →ₗ[ℝ] Tensor

export Columns (profile)

section
variable [Columns]

/-- Leading term condition at the wall. -/
def Lead (h : Tensor) (b : Coeff) (p : V 4) : Prop :=
  χ p = π / 2 → JOrder 4 (h - (fun x => z x ^ 3 • profile b x)) p

/-- Compact form of the Killing equation on AdS. -/
def Drift (Y : V 4 → V 4) (p : V 4) : Prop :=
  ∃ a : ℝ,
    dz p ⬝ᵥ Y p = a * z p ∧
    fderiv ℝ emptyMetric p (Y p) + (jacmat Y p)ᵀ * emptyMetric p +
      emptyMetric p * jacmat Y p = (2 * a) • emptyMetric p

def reading (b : Coeff) (Y : V 4 → V 4) (p : V 4) : ℝ :=
  (profile b p *ᵥ Y p) 0

structure Exhibits (Y : Coeff →ₗ[ℝ] (V 4 → V 4)) : Prop where
  killing (b : Coeff) (p : V 4) (hp : χ p ≤ π / 2) :
    Smooth (Y b) p ∧ Drift (Y b) p
  test (b : Coeff) (p : V 4) (hp : χ p = π / 2) :
    IsTensor (profile b) p ∧ 0 ≤ reading b (Y b) p
  strict (b : Coeff) (hb : b ≠ 0) :
    ∃ x : V 3, rad x = π / 2 ∧ 0 < reading b (Y b) (tx 0 x)
  /-- Boundary flux produced by multiplying the perturbation by
  a cutoff in time. -/
  flux {h : Tensor} {b : Coeff} {T : ℝ}
      (hh : ∀ p ∈ zone T, IsTensor h p ∧ Lead h b p)
      {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ R : Tensor, ∀ p ∈ zone T, IsTensor R p ∧
      lin emptyMetric (fun q => f (q 0) • h q) p = z p ^ 4 • R p ∧
      (χ p = π / 2 →
        dz p ⬝ᵥ ((emptyMetric p)⁻¹ *ᵥ (R p *ᵥ Y b p)) =
        -(3 / 2) * deriv f (p 0) * reading b (Y b) p)

class ColumnLaw : Prop where
  fields : ∃ Y, Exhibits Y

class Obstruction : Prop where
  /-- Read off the wall profile via a linear functional on the
  linearized constraints. It's bounded in a simple weighted norm.
  Only its behavior on certain fields in the open ball is important. -/
  read : ∃ L : (V 3 → V 4) →ₗ[ℝ] Coeff,
    (∃ C : ℝ, ∀ (w : V 3 → V 4) (a : ℝ),
      (∀ x : V 3, rad x < π / 2 →
        ContinuousAt w x ∧ ‖w x‖ ≤ a * z (tx 0 x) ^ 4) →
      ‖L w‖ ≤ C * a) ∧
    ∀ (T : ℝ), 0 < T → ∀ (h : Tensor) (b : Coeff),
      (∀ p ∈ zone T, IsTensor h p ∧ Lead h b p) →
      L (fun x => (lin emptyMetric h (tx 0 x)).col 0) = b

end

/-! ### Completion of the wall expansion -/

/-- Empty space gauge through second order at the wall. -/
def Hem (g : Tensor) (p : V 4) : Prop :=
  χ p = π / 2 → JOrder 3 (g - emptyMetric) p

abbrev ArrayFamily [Dial] := Control × Coeff → Tensor

variable [Request] [Design]

section
variable [Moment] [Dial]

/-- Range of column coefficients. Bigger than any `slack`. -/
def coeffs : Set Coeff := Metric.closedBall 0 (Real.sqrt m)
def rangeSet : Set (Control × Coeff) := controlSet ×ˢ coeffs

omit [Dial] in
theorem zero_mem_coeffs : 0 ∈ coeffs :=
  Metric.mem_closedBall_self (Real.sqrt_nonneg m)

/-- Required fixing of certain exact solutions. -/
def Pin (q : Control) : Prop := q.1 = 1 ∧ amp q = 0

/-- Margin for agreement to the center side, and larger margin for
endpoint. -/
def Save (q : Control) (p : V 4) : Prop :=
  χ p < rim + 0.008 * r1 ∨ (q.1 = 1 ∧ χ p < 8000 * r0) ∨ Pin q

/-- Exterior points of the t = 0 slice, including seam. -/
def outer : Set (V 4) :=
  {p | p 0 = 0 ∧ χ p ≤ π / 2 ∧ rim - 0.004 * r1 ≤ χ p}

end

variable [Scene] [Dial]

/-- Input trial for wall completion. -/
structure Prelude (g : Hy Batch) : Prop where
  regular : Ev (∀ q ∈ controlSet, ∀ p ∈ zone (30 * r0),
    Basic 1 ∞ (g q) p ∧ Hem (g q) p)
  varies : Ev (Varies (zone (30 * r0)) g)
  early : Ev (∀ q ∈ controlSet, ∀ p ∈ zone (30 * r0), χ p = π / 2 →
    JOrder 5 (Q (g q)) p ∧ (Pin q → Compatible (g q) p))
  close {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ zone (30 * r0)) →
    AllJetAt .base (M ^ (0.30 : ℝ)) (g q - emptyMetric) p
  error {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ zone (30 * r0) ∧ χ p = π / 2) →
    AllJetAt .base (slack q) (Q (g q)) p

variable [Columns]

/-- Continuity and Lipschitz condition in the column parameters. -/
structure Steering (T : Hy ℝ) (H : Hy ArrayFamily) : Prop where
  varies : Ev (∀ a ∈ rangeSet, ∀ p ∈ zone T, TendsCAt ∞ (𝓝[rangeSet] a) H (H a) p)
  lip {q : Hy Control} {b b' : Hy Coeff} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ b ∈ coeffs ∧ b' ∈ coeffs ∧ p ∈ zone T) →
    AllJetAt .base ‖b - b'‖ (H (q, b) - H (q, b')) p

/-- Perturbation to achieve compatibility. -/
structure Completion (g : Hy Batch) (D : Hy ArrayFamily) : Prop
    extends Steering (27 * r0) D where
  regular : Ev (∀ a ∈ rangeSet, ∀ p ∈ zone (27 * r0),
    IsTensor (D a) p ∧ Lead (D a) a.2 p ∧ Compatible (g a.1 + D a) p)
  support : Ev (∀ a ∈ rangeSet, ∀ p ∈ zone (27 * r0),
    χ p < 1 ∨ (Pin a.1 ∧ a.2 = 0) → D a p = 0)
  cost {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ zone (27 * r0)) →
    AllJetAt .base (slack q) (D (q, 0)) p

class WallPrep : Prop where
  complete {g : Hy Batch} (hg : Prelude g) : ∃ D, Completion g D

/-! ### Constraint solver -/

/-- Input with column freedoms.

On a margin at the seam the residual already vanishes at bottom.
For endpoint we also require it to vanish through 9000 launch radii;
for pinned, throughout `outer`.
-/
structure Adjustable (G : Hy ArrayFamily) : Prop
    extends Steering (26 * r0) G where
  regular : Ev (∀ a ∈ rangeSet, ∀ p ∈ zone (26 * r0),
    Basic 1 ∞ (G a) p ∧ Hem (G a) p ∧ Compatible (G a) p)
  lead : Ev (∀ q ∈ controlSet, ∀ b ∈ coeffs, ∀ b' ∈ coeffs, ∀ p ∈ zone (26 * r0),
    Lead (G (q, b) - G (q, b')) (b - b') p)
  inner : Ev (∀ a ∈ rangeSet, ∀ p ∈ zone (26 * r0),
    χ p < 1 → G a p = G (a.1, 0) p)
  bottom : Ev (∀ q ∈ controlSet, ∀ p ∈ outer,
    χ p ≤ rim + 0.015 * r1 ∨ (q.1 = 1 ∧ χ p ≤ 9000 * r0) ∨ Pin q →
    Q (G (q, 0)) p = 0)
  close {a : Hy (Control × Coeff)} {p : Hy (V 4)} :
    Ev (a ∈ rangeSet ∧ p ∈ zone (26 * r0)) →
    AllJetAt .base (M ^ (0.20 : ℝ)) (G a - emptyMetric) p
  error {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ outer) →
    AllJetAt b1 (slack q) (Q (G (q, 0))) p

/-- Modified trial. -/
structure Anchored (G : Hy ArrayFamily) (g : Hy Batch) : Prop where
  regular : Ev (∀ q ∈ controlSet, ∀ p ∈ zone (25 * r0),
    Basic 1 ∞ (g q) p ∧ Hem (g q) p ∧ Compatible (g q) p)
  support : Ev (∀ q ∈ controlSet, ∀ p ∈ zone (25 * r0), Save q p → g q p = G (q, 0) p)
  varies : Ev (Varies (zone (25 * r0)) g)
  constraint : Ev (∀ q ∈ controlSet, ∀ p ∈ outer, OnShell (g q) p)
  cost {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ zone (25 * r0)) →
    AllJetAt b1 (slack q) (g q - G (q, 0)) p

class Anchor : Prop where
  anchor {G : Hy ArrayFamily} (hG : Adjustable G) : ∃ g, Anchored G g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
