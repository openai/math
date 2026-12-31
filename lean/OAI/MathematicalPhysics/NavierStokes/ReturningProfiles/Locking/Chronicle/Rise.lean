module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober.Estimates

/-!
# Normalized secants

In the two-history comparison, `rise σ x y` denotes the normalized
change of a field (or other quantity) from `x` to `y`.
-/

open OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Prober
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle

open Locking
open scoped Analysis.VectorCalculus.FastVector

/-- Normalized secant. -/
def rise {E : Type*} [Sub E] [SMul ℝ E] (σ : ℝ) (x y : E) :=
  σ⁻¹ • (y - x)

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (σ : ℝ) (x x' y y' : E)

lemma rise_add :
    rise σ (x + x') (y + y') = rise σ x y + rise σ x' y' := by
  rw [rise, add_sub_add_comm, smul_add]
  rfl

lemma rise_sub :
    rise σ (x - x') (y - y') = rise σ x y - rise σ x' y' := by
  rw [rise, sub_sub_sub_comm, smul_sub]
  rfl

lemma rise_smul (a b : ℝ) :
    rise σ (a • x) (b • y) = b • rise σ x y + rise σ a b • x := by
  rw [rise, rise, rise, smul_eq_mul]
  module

lemma rise_scale (h : σ ≠ 0) : σ • rise σ x y = y - x :=
  smul_inv_smul₀ h _

lemma norm_rise {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) (h : 0 ≤ σ) : ‖rise σ x y‖ = σ⁻¹ * ‖y - x‖ :=
  norm_smul_of_nonneg (inv_nonneg.mpr h) _

end

lemma rise_apply {X E : Type*} [Sub E] [SMul ℝ E] (σ : ℝ) (f g : X → E) (x : X) :
    rise σ f g x = rise σ (f x) (g x) := rfl

lemma safe_rise
    {f g : R3 → R3} (hf : Safe f) (hg : Safe g) (σ : ℝ) :
    Safe (rise σ f g) :=
  (hg.sub hf).smul _

lemma rise_curl {f g : R3 → R3} (hf : Safe f) (hg : Safe g) (σ : ℝ) :
    rise σ (curl f) (curl g) = curl (rise σ f g) := by
  rw [rise, rise, curl_op.const_smul_pi,
    show curl (g - f) = curl g - curl f from
      funext fun x => curl_op.sub_pi (hg.diff x) (hf.diff x)]

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Chronicle
