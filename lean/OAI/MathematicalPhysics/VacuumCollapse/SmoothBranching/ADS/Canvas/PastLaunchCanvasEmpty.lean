module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The empty reference for launch coordinates

The compact Einstein-cylinder metric in Canvas conventions at scale 1
(AdS units), in geodesic coordinates. In particular the conformal factor
is `cos χ` and the wall is at `χ = π / 2`, where `χ` is coordinate radius.
Compare `ESU.compact`, on ESU itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Real ContDiff Matrix Matrix.Norms.Elementwise

def emptyScreen (p : V 4) : Mat 4 4 :=
  let e : V 4 := tx 1 0
  let n := tx 0 (dir (sp p))
  1 - Matrix.vecMulVec e e - Matrix.vecMulVec n n

def emptyMetric (p : V 4) : Mat 4 4 :=
  eta 4 + (Real.sinc (rad (sp p)) ^ 2 - 1) • emptyScreen p

lemma emptyMetric_eq_of_sp {p q : V 4} (h : sp p = sp q) :
    emptyMetric p = emptyMetric q := by
  simp only [emptyMetric, emptyScreen, h]

lemma shift_emptyMetric (t : ℝ) : shift t emptyMetric = emptyMetric := by
  funext p
  apply emptyMetric_eq_of_sp
  rw [sp_add, sp_tx, add_zero]

lemma emptyMetric_center {p : V 4} (h : sp p = 0) : emptyMetric p = eta 4 := by
  rw [emptyMetric, h, rad_zero, Real.sinc_zero, one_pow, sub_self, zero_smul, add_zero]

lemma emptyMetric_zero : emptyMetric 0 = eta 4 :=
  emptyMetric_center rfl

/-- Contract: empty model identities. -/
class EmptyAPI : Prop where
  smooth : ContDiff ℝ ∞ emptyMetric
  deriv_center {p : V 4} (hp : sp p = 0) : fderiv ℝ emptyMetric p = 0

  bil_eq (p v w : V 4) :
    bil (emptyMetric p) v w =
      -(v 0 * w 0) + (sp v ⬝ᵥ sp w) +
      (Real.sinc (rad (sp p)) ^ 2 - 1) *
        ((sp v ⬝ᵥ sp w) - (dir (sp p) ⬝ᵥ sp v) * (dir (sp p) ⬝ᵥ sp w))
  time (p : V 4) : emptyMetric p *ᵥ tx 1 0 = -tx 1 0
  radial (p : V 4) : emptyMetric p *ᵥ tx 0 (sp p) = tx 0 (sp p)
  gauss (p : V 4) : emptyMetric p *ᵥ p = eta 4 *ᵥ p
  inv_eq {p : V 4} (hp : rad (sp p) < π) :
    (emptyMetric p)⁻¹ =
      eta 4 + ((Real.sinc (rad (sp p)) ^ 2)⁻¹ - 1) • emptyScreen p

  sliced {p : V 4} (hp : rad (sp p) < π) : Sliced (emptyMetric p)
  valid {p : V 4} (hp : rad (sp p) ≤ π / 2) : Valid 1 ∞ emptyMetric p
  fg (p : V 4) : FG 1 emptyMetric p
  radial_geodesic (v : V 4) (t : ℝ) (hp : rad (sp (t • v)) < π) :
    Coord.christApply emptyMetric (t • v) v v = 0

  ortho (B : Mat 4 4) (hB : Bᵀ * B = 1)
    (he : B *ᵥ tx 1 0 = tx 1 0 ∨ B *ᵥ tx 1 0 = -tx 1 0) (p : V 4) :
    pull (emptyMetric (B *ᵥ p)) B = emptyMetric p
  rev_emptyMetric : rev emptyMetric = emptyMetric

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas
