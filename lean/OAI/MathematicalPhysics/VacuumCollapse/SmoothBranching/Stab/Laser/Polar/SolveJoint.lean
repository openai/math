module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveInnerAPI

/-!
# Joint polar solvers

Two ingredients of geometric optics at a fully visible focus, cf. V K3.3
(inner-column correction with longitudinal bandwidth, leakage, blended
phase) and K4.2 (singular slow subtraction at timelike axis). These are
operators with the same choice for all internal arguments, to facilitate
solving simultaneously in families with uniform estimates (also for
the prescription of radiation data).

Scale `K` is unlimited and the budget for profile estimates is subpower.
Width in the nonzero-harmonic case can be specified relative to another
width scale `w`, even infinitesimal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

class JointSolver where
  mean (d' d K : ℝ) (f : V 4 → ℝ) : V 4 → ℝ
  helm (d' d : ℝ) (k : ℤ) (φ : V 3 → ℝ) (K : ℝ)
    (f : V 4 → ℂ) : (V 4 → ℂ) × (V 4 → ℂ)
  sing {I : Type} [Fintype I] (d' d K : ℝ) (P : V 4 → WJ.LC I ℝ) (ε : ℝ)
    (f : V 4 → I → ℝ) : (V 4 → I → ℝ) × (V 4 → I → ℝ)

class JointTheory [JointSolver] : Prop where
  /-- Poisson. Source order -3, correction order -1. -/
  solve_mean {d' d : ℝ} (hd' : 0 < d') (hd : d' < d) {K : Hy ℝ} (hK : Huge 0 K)
    {f : Hy (V 4 → ℝ)} (hf : Far (Budget.subpow 0 K) d (fun z ↦ kap 1 z ^ 3 • f z)) :
    let u : Hy (V 4 → ℝ) := JointSolver.mean d' d K f
    Far (Budget.subpow 0 K) d' (fun z ↦ kap 1 z • u z) ∧
    Ev (∀ t, |t| < d' →
      lap3 (vSec u t) = vSec f t ∧
      (vSec f t = 0 → vSec u t = 0))
  /-- Helmholtz with blended phase and radiation field. -/
  solve {d' d : ℝ} (hd' : 0 < d') (hd : d' < d) {k : ℤ} (hk : k ≠ 0)
    {φ : V 3 → ℝ} (hφ : BlendPhase φ) {K : Hy ℝ} (hK : Huge 0 K)
    {w : Hy ℝ} (hw : Ev (0 < w ∧ w ≤ 1))
    {f : Hy (V 4 → ℂ)} (hf : Far (Budget.subpow 0 K) d (fun z ↦ kap 1 z ^ 3 • f z))
    (hr : ∀ δ : ℝ, 0 < δ → Ev (∀ t, |t| < d → HelmReady φ k (δ*w) (vSec f t))) :
    let u : Hy (V 4 → ℂ) := (JointSolver.helm d' d k φ K f).1
    let A : Hy (V 4 → ℂ) := (JointSolver.helm d' d k φ K f).2
    Far (Budget.subpow 0 K) d' (fun z ↦ kap 1 z • u z) ∧
    (∀ z : Hy (V 4), ‖z‖ ≲ 1 → TameAt (Budget.subpow 0 K) A z) ∧
    Ev (∀ t, |t| < d' →
      helm k (ph φ k (vSec u t)) = ph φ k (vSec f t) ∧
      (vSec f t = 0 → vSec u t = 0) ∧
      (∀ v, rad v = 1 →
        Tendsto (fun p : ℝ ↦ p⁻¹ • vSec u t (p⁻¹ • v)) (𝓝[>] 0) (𝓝 (vSec A t v)))) ∧
    ∀ δ : ℝ, 0 < δ → Ev (∀ t, |t| < d' →
      RapidOff (δ*w) (vSec u t) ∧
      ∀ v, rad v = 1 → v 2 < 1 - δ*w → vSec A t v = 0)
  /-- Singular subtraction returning a correction and a smooth remainder.
  Source weight -2, correction weight 0. Exact temporal support. -/
  solve_sing {I : Type} [Fintype I] {d' d : ℝ} (hd' : 0 < d') (hd : d' < d)
    {K : Hy ℝ} (hK : Huge 0 K)
    {P : Hy (V 4 → WJ.LC I ℝ)}
    (hP : ∀ z : Hy (V 4), Ev (diamond d z) → TameAt Budget.base P z)
    (ha : ∀ t : Hy ℝ, Ev (|t| < d) →
      ∃ c : Hy ℝ, 1 ≲ c ∧ Ev ((P (tx t 0)).a = c • SmoothBranching.eta 4))
    {ε : Hy ℝ} (hε : Ev (0 < ε)) (hε' : ε⁻¹ ≲[Budget.subpow 0 K] 1)
    {f : Hy (V 4 → I → ℝ)} (hf : Axis (Budget.subpow 0 K) d (fun z => rz z ^ 2 • f z)) :
    let u : Hy (V 4 → I → ℝ) := (JointSolver.sing d' d K P ε f).1
    let w : Hy (V 4 → I → ℝ) := (JointSolver.sing d' d K P ε f).2
    Axis (Budget.subpow 0 K) d' u ∧
    (∀ z : Hy (V 4), Ev (diamond d' z) → TameAt (Budget.subpow 0 K) w z) ∧
    Ev (∀ z, punct d' z → (P z).resid (WJ.j2 u z) = f z + w z) ∧
    Ev (∀ z, diamond d' z →
      (ε ≤ rz z → u z = 0) ∧
      ((∀ᶠ q in 𝓝 (tx (z 0) 0), punct d q → q 0 < z 0 → f q = 0) → u z = 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
