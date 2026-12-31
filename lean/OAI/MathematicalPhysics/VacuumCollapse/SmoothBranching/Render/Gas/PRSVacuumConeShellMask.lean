module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Phase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# Masking a phase-space field in its base variable

Used in the core to patch launch data, and to patch the inputs to the
statistical wave construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

public section
noncomputable section

open Cyl
open scoped ContDiff FastInstances

variable {l k n : ℕ} {φ : V n → ℝ} {F : Phase n} {x : V n} {p : V 3}

theorem IsPhase.lmul {j : ℕ∞ω} (h : IsPhase l j F)
    (hφ : ∀ x, x ≠ 0 → ContDiffAt ℝ j φ x) :
    IsPhase l j (φ • F) where
  at_zero := by rw [Pi.smul_apply', h.at_zero, smul_zero]
  profile x := (h.profile x).smul _
  contDiffAt hx := ((hφ _ hx).comp _ contDiffAt_fst).mul (h.contDiffAt hx)

theorem pnorm_lmul (h : IsPhase l k F) (hφ : ContDiffAt ℝ k φ x) (hx : x ≠ 0) :
    pnorm k (φ • F) x p ≤ 2 ^ k * cnorm k φ x * pnorm k F x p := by
  let f := fun y => φ (rad x • y)
  have hf : ContDiffAt ℝ k f (dir x) :=
    ContDiffAt.comp (f := (rad x • ·)) _ (by rwa [rad_smul_dir])
      (contDiffAt_id.const_smul _)
  rw [pnorm, show Function.uncurry (dilate (rad x) (φ • F)) =
    (f ∘ Prod.fst) * Function.uncurry (dilate (rad x) F) from rfl, pnorm, cnorm]
  refine (jnorm_mul (hf.comp (dir x, p) contDiffAt_fst) (h.at_dir hx)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (jnorm_nonneg ..))
  let π := ContinuousLinearMap.fst ℝ (V n) (V 3)
  have hπ : ‖π‖ ≤ 1 :=
    π.opNorm_le_bound zero_le_one (fun z => (norm_fst_le _).trans_eq (one_mul _).symm)
  exact (jnorm_comp_clm (y := (dir x, p)) π hf).trans (by
    rw [max_eq_left hπ, one_pow, one_mul]; exact le_rfl)

theorem PhaseBall.lmul {r s : ℝ} (h : PhaseBall l k F r) (hφ : CdBall k φ s) :
    PhaseBall l k (φ • F) (2 ^ k * s * r) where
  isPhase := h.isPhase.lmul (fun _ => hφ.isCd.contDiffAt)
  nonneg := mul_nonneg (mul_nonneg (by positivity) hφ.nonneg) h.nonneg
  bound hx := (pnorm_lmul h.isPhase (hφ.isCd.contDiffAt hx) hx).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hφ.bound hx) (by positivity)) (h.bound hx)
    (jnorm_nonneg ..) (mul_nonneg (by positivity) hφ.nonneg))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
