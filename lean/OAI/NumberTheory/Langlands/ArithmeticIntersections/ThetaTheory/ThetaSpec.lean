module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaDefs
public import OAI.Analysis.Langlands.FourierDefs

/-!
# API for the positive theta kernel

See P1 scalar:xi. `thetaB` is useful again in applications to pulse construction.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open scoped ContDiff

/-- Properties of Riemann's xi kernel, independent of arithmetic hypotheses. -/
class ThetaTheory : Prop where
  pos (x : ℝ) : 0 < thetaB x
  even (x : ℝ) : thetaB (-x) = thetaB x
  smooth : ContDiff ℝ ∞ thetaB
  decay (n : ℕ) : ∃ C : ℝ, ∀ x : ℝ,
    |iteratedDeriv n thetaB x| ≤ C * Real.exp (-Real.exp (2 * |x|))
  integrable (s : ℂ) : LaplaceIntegrable (fun x => (thetaB x : ℂ)) s
  laplace_eq (s : ℂ) : laplace (fun x => (thetaB x : ℂ)) s = xi (1 / 2 + s)
  xi_eq (s : ℂ) (hs : s ≠ 0) (hs' : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s / 2
  xi_entire : Differentiable ℂ xi
  zero_iff (t : ℝ) :
    angFT (fun x => (thetaB x : ℂ)) t = 0 ↔ riemannZeta (1 / 2 + Complex.I * t) = 0
  zeta_ne_zero : riemannZeta (1 / 2) ≠ 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections
