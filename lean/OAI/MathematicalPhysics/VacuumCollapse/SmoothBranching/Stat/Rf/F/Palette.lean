module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.SeedLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Specifying a spectral seed

A scalar density ("ink") on phase space determines a TT-isotropic
spectral covariance for gravity via `Lift`. We use both signs, so that
the mean current has contributions with factor `2 × 2 × (1/4)`:
two signs, two TT degrees, current normalization (cf. `Wave.LiftAPI`).

The ink uses rescaled frequency. Its fourth radial moment is what should
match the physical brightness. The covariance itself uses actual
frequency, as in the analytic Rf estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open Ultra

abbrev Ink := V 3 → V 3 → ℝ

namespace Ink

def bright (μ : Ink) (z : PS 3) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * μ z.1 (r • z.2)

variable [Freq]

structure Good (μ : Hy Ink) : Prop where
  per : Ev (∀ p, TPer fun x => μ x p)
  hard : ∃ S : Hy ℝ, Ev (0 < S) ∧ S ≲[subpow] 1 ∧
    Ev (∀ x p, μ x p ≠ 0 → S⁻¹ ≤ rad p ∧ rad p ≤ S)
  jet (z : Hy (PS 3)) (d : ℝ) : Ev (z.2 ≠ 0) →
    AllJetAt sharp (rad z.2 ^ d) (fun y : PS 3 => μ y.1 y.2) z

def Paint (μ : Hy Ink) (b : Hy (V 3 → V 3 → ℝ)) : Prop :=
  ∀ z : Hy (PS 3), Ev (rad z.2 = 1) →
    AllJetAt sharp (Freq.N⁻¹) (fun y => bright μ y - b y.1 y.2) z

end Ink

/-- Scalar multiplier of positive-sign covariance at spatial frequency η. -/
def price (m : Mat 4 4) (η : V 3) (d : ℝ) : ℝ :=
  (2 * Real.pi)^3 * d / (m.det * (-Bichar.aff (metric m) η))

def qPos (m : Mat 4 4) (i : Tcr) (η : V 3) (l : LongValue) (d : ℝ) : Matrix I I ℂ :=
  let A := Lift m i true η l
  price m η d • (A * Aᴴ)

def qDay (N : ℝ) (u : V 3 → Raw) (l : Long) (μ : Ink) : MSym 3 I I :=
  fun z =>
    let η := N⁻¹ • z.2
    qPos (u z.1).cof (u z.1).I η (l (z.1, η)) (μ z.1 η)

def qInit (N : ℝ) (u : V 3 → Raw) (l : Long) (μ : Ink) : MSym 3 I I :=
  let q := qDay N u l μ
  fun z => q z + (q (z.1, -z.2)).map (starRingEnd ℂ)

lemma price_scale (m : Mat 4 4) (η : V 3) (d : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    price m (r • η) d = r⁻¹ * price m η d := by
  have h : Bichar.aff (metric m) (r • η) = r * Bichar.aff (metric m) η :=
    congrFun (raised_scale m true η hr) 0
  rw [price, price, h, ← mul_neg, mul_left_comm m.det r, mul_comm r, ← div_div,
    div_eq_mul_inv, mul_comm]

lemma cd_price {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ∞ω} {z : Z}
    {m : Z → Mat 4 4} {η : Z → V 3} {d : Z → ℝ}
    (dm : ContDiffAt ℝ k m z) (dη : ContDiffAt ℝ k η z) (dd : ContDiffAt ℝ k d z)
    (hm : TimeFrame (m z)) (hη : η z ≠ 0) :
    ContDiffAt ℝ k (fun y => price (m y) (η y) (d y)) z :=
  (contDiffAt_const.mul dd).div
    (dm.matrix_det.mul (contDiffAt_pi.mp (cd_raised true dm dη hm hη) 0).neg)
    (mul_ne_zero hm.det (neg_ne_zero.mpr (raised_ne (σ := true) hm hη)))

lemma qPos_sum (m : Mat 4 4) (i : Tcr) (η : V 3) (l : LongValue) (d : ℝ) :
    qPos m i η l d =
      price m η d • ∑ j,
        let v := lifted m i true η l (Wave.polUnit j)
        Matrix.vecMulVec v (star v) := by
  refine congrArg (_ • ·) ?_
  ext j k : 2
  rw [Matrix.sum_apply]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
