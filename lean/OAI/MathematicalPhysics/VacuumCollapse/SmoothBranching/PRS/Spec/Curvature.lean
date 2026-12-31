module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Center
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox

/-!
# Interface for curvature calculations

For the spectral argument, PRS I.C and SB Rb.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo
open Polaris Bichar Cyl

class CurvatureAPI : Prop where
  /-- The variation of Cartesian Ricci, read on panel frames. -/
  formula : ∀ {S : Box}, S.Valid → ∀ {i : Bool} {y : ℝ},
    y < S.top i → y ≠ S.p.c i →
    ∀ {m : ℕ} {lam : ℂ} {a : Fin 2} {P : Profile m} {h : Met},
    ContDiffAt ℝ 2 P.state y →
    (∀ᶠ t in 𝓝 y, (deriv P.state t).1 = du ((S.p.rad i).l t) (P.state t)) →
    (∀ᶠ t in 𝓝 y, ∀ (s : ℝ) (g : SO),
      (S.panel i).read h (s,t) g =
        S.a i (s,t) • realMat a (Complex.exp (-lam * s) •
          Polar.eval (S.q i t) g (P.state t).1)) →
    ∀ (s : ℝ) (g : SO), ContDiffAt ℝ 2 h ((S.panel i).atFrame (s,y) g) →
      (S.panel i).read
          (fun x => deriv (fun t : ℝ => Coord.ricci (met S.g + t • h) x) 0) (s,y) g =
        realMat a (Complex.exp (-lam * s) • Source.eval g (curvature (S.p.rad i) lam P y))
  /-- Propagate vanishing for residuals. Only evolution slots are
  assumed zero, and only off the horizon. The tensor is in physical
  Cartesian coordinates, with trace reversal understood in the
  conservation condition. -/
  propagate : ∀ {S : Box}, S.Valid → ∀ {i : Bool} {J : Set ℝ},
    IsOpen J → IsPreconnected J → J ⊆ Iio (S.top i) →
    (S.p.c i ∈ J → S.p.Small i 2) →
    ∀ {T : Met},
    (∀ x ∈ S.Domain i J, ContDiffAt ℝ 1 T x) →
    (∀ x ∈ S.Domain i J, Conserved (met S.g) T x) →
    (∀ y ∈ J, y ≠ S.p.c i → ∀ s g, ∃ (m : ℕ) (t : Source m) (a : Fin 2) (c : ℂ),
      (S.panel i).read T (s,y) g = realMat a (c • Source.eval g t) ∧
      t.1 = 0 ∧ t.2.2 = 0) →
    ∀ {y}, y ∈ J → (∀ s g, T ((S.panel i).atFrame (s,y) g) = 0) →
      ∀ x ∈ S.Domain i J, T x = 0
  /-- Identification of reduced solutions on the collar at the center end.
  In particular, all Ricci slots are satisfied there. -/
  collar : ∀ {p : Pair}, p.Valid → ∀ {i : Bool} {lam : ℂ} {m n : ℕ},
    1 ≤ n →
    ∀ {M : ℝ → State m}, FlatPatch lam M →
    ∀ {P : Profile m} {F : Force m},
    P.Starts (M (-4)) →
    (∀ y ∈ Ioo (-4) (-3.9), F.state y = 0) →
    (∀ y ∈ Ioo (-4) (-3.9), ReducedAt (p.rad i) lam n F P y) →
      ∀ y ∈ Ioo (-4) (-3.9), P.IsAt y (M,0) ∧ FullAt (p.rad i) lam F P y
  /-- In vacuum the flat patches give solutions on the whole
  primary interval. -/
  vacuum : ∀ {p : Pair}, p.Valid → ¬p.Live →
    ∀ {lam : ℂ} {m : ℕ} {M : ℝ → State m}, FlatPatch lam M →
    ∀ (i : Bool) (n : ℕ), ∀ y ∈ Ioo (-4) (p.c i),
      ReducedAt (p.rad i) lam n 0 (M,0) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
