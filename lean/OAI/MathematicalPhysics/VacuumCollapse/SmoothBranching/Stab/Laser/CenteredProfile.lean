module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Oscillation against smooth sensors

Nonstationary version of angular-profile decay with nonvanishing gradient
instead of explicit field (cf. also `Ultra.nonstationary` and the similar
coordinate construction there).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CenteredProfile

set_option autoImplicit false

noncomputable section

open scoped Ultra.Grow

open Ultra Set Function MeasureTheory
open scoped FastInstances FastInstances.Normed

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

open InnerProductSpace in
omit [FiniteDimensional ℝ X] in
private theorem rise {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (e : X ≃L[ℝ] Y) :
    ∃ (P : (X →L[ℝ] ℝ) →L[ℝ] X) (C : ℝ), ∀ L : X →L[ℝ] ℝ, ‖L‖ ^ 2 ≤ C * L (P L) := by
  let e' := e.arrowCongr (.refl ℝ ℝ)
  let T : (X →L[ℝ] ℝ) ≃L[ℝ] Y := e'.trans (toDual ℝ Y).symm.toContinuousLinearEquiv
  let P := T.trans e.symm
  refine ⟨P, ‖T.symm.toContinuousLinearMap‖ ^ 2, fun L => ?_⟩
  have h := T.symm.toContinuousLinearMap.le_opNorm (T L)
  change ‖T.symm (T L)‖ ≤ _ at h
  rw [T.symm_apply_apply] at h
  change ‖L‖ ^ 2 ≤ _ * e' L (T L)
  rw [← toDual_symm_apply]
  change ‖L‖ ^ 2 ≤ _ * inner ℝ (T L) (T L)
  rw [real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

variable {b : Budget} {A : Hy ℝ} {φ : Hy (X → ℝ)} {S : Hy (Set X)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {f : Hy (X → ℝ → E)}

/-- `CenteredProfile.nonstationary` for controlled nonstationary phase. -/
public theorem nonstationary_grad (W : Hy ℝ) (k : ℕ)
    (hS : Ev (IsCompact S)) (h : Ev (CenteredProfile S f))
    (hf : ∀ x : Hy X, Ev (x ∈ S) → ∀ θ : Hy ℝ, JetAt b k A (uncurry f) (x, θ))
    (hφ : ∀ x : Hy X, Ev (x ∈ S) →
      JetAt b (k + 1) 1 φ x ∧ 1 ≲[b] ‖fderiv ℝ φ x‖) :
    |W| ^ k * ‖∫ x, f x (W * φ x) ∂μ‖ ≲[b] A * μ.real S := by
  obtain ⟨P, C, hP⟩ := rise (X := X) toEuclidean
  let q : Hy (X → ℝ) := fun x => fderiv ℝ φ x (P (fderiv ℝ φ x))
  let V : Hy (X → X) := fun x => (q x)⁻¹ • P (fderiv ℝ φ x)
  have lo (x : Hy X) (hx : Ev (x ∈ S)) : 1 ≲[b] q x := by
    have lower : Ev (‖fderiv ℝ φ x‖ ^ 2 ≤ C * q x) := .of_forall (hP _)
    ugrow [lower, (hφ x hx).2]
  have nz (x : Hy X) (hx : Ev (x ∈ S)) : Ev (q x ≠ 0) := by ugrow [lo x hx]
  refine nonstationary (V := V) W k hS h hf ?_ ?_
  · intro x hx
    have jd := (hφ x hx).1.fderiv
    have jq : JetAt b k 1 q x :=
      (jd.clm_apply (jd.map P) (.const k)).mono (.const _)
    exact ((jq.inv_real (lo x hx) (nz x hx) (.const _)).smul
      (jd.map P) (.const _)).mono (.const _)
  · refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [(hφ x hx).1.cd, nz x hx] with _ hc hn
    refine ⟨hc.of_le (by exact_mod_cast Nat.succ_pos k), ?_⟩
    unfold V
    rw [map_smul]
    exact inv_mul_cancel₀ hn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CenteredProfile
