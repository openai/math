module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs

/-!
# Spatial operators on all scales

An order-m operator in this spatial calculus has support (as matrix in
spectral variables) where the sizes of input and output frequency are
comparable. The estimates use the single-scale `Snap` criterion of any
standard depth, localizing to annuli by scalar spectral multipliers.
We call the resulting all-scale criterion `Roll`.

Used in particular for spatial para-diagonalization and propagation
(ADS Xlocal–Xray).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J E : Type}

/-- Test cutoff: smooth and supported in a compact subinterval of (0,∞). -/
structure RingCut (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : ∃ L : ℝ, 1 ≤ L ∧ ∀ x, χ x ≠ 0 → L⁻¹ ≤ x ∧ x ≤ L

/-- Localization in the annulus of size p. -/
def ringOp (χ : ℝ → ℝ) (p : ℝ) : SOp I I :=
  MatOp.diag fun q => (χ (slam q.1 / p) : ℂ)

/-- Normalized, localized symbol. -/
def ringSym [SMul ℝ E] (χ : ℝ → ℝ) (p : ℝ)
    (a : S3 → V 3 → E) (x : S3) (ξ : V 3) : E :=
  χ (rad ξ) • a x (p • ξ)

/-- Spatial operator with symbol. The symbol at zero frequency plays no
role; nor does the time period (used for convenience of sharing the
single-scale criterion with spacetime operators).
See `Snap` for the meaning of k (typically one or two). -/
structure Roll [HPeriod] [Fintype I] [Fintype J]
    (b : Budget) (A : Hy ℝ) (m : ℝ) (k : ℕ)
    (X : Hy (SOp I J)) (a : Hy (Page.space.Sym I J)) : Prop where
  supp : ∃ L : ℝ, Ev (∀ j i, X.get j i ≠ 0 →
    slam i.1 ≤ L * slam j.1 ∧ slam j.1 ≤ L * slam i.1)
  left {χ : ℝ → ℝ} (hχ : RingCut χ) {p : Hy ℝ} (hp : Ev (1 ≤ p)) (n : ℕ) :
    Snap .space b (A * p ^ m) p 1 n k (ringOp χ p ⊚ X) (ringSym χ p a)

/-- Symbol depending on spacetime point and spatial frequency (frame
components). -/
abbrev SpatialSym (I J : Type) := ESU → V 3 → Matrix J I ℂ

/-- Smooth symbol estimates away from spatial frequency zero. -/
structure SpatialSymbol [HPeriod] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (A : Hy ℝ) (m : ℝ) (a : Hy (ESU → V 3 → E)) : Prop where
  per : Ev (∀ ξ, ξ ≠ 0 → Per (fun q => a q ξ))
  jet (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4))
      (c : ℝ) (hc : 0 < c) (ξ : Hy (V 3)) (hξ : Ev (c ≤ ‖ξ‖)) :
    AllJetAt b (A * brk ξ ^ m)
      (fun z : V 4 × V 3 => a (s.pt (x + z.1)) (ξ + brk ξ • z.2))
      0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
