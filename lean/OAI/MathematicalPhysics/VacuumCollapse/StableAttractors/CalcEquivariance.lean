module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Linear symmetries of derivatives, even for nonsmooth functions

For instance, covariance of (totalized) derivatives under dilation of momentum.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open Filter Topology
open scoped Accelerate FastAdditive

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {x : E} {c : ℝ}

theorem fderiv_intertwines (L : E ≃L[ℝ] F) (M : G ≃L[ℝ] H) {f : E → G} {g : F → H}
    (h : ∀ᶠ y in 𝓝 x, g (L y) = M (f y)) (v : E) :
    fderiv ℝ g (L x) (L v) = M (fderiv ℝ f x v) := /-impl-/ by
  change g ∘ L =ᶠ[𝓝 x] M ∘ f at h
  have d := h.fderiv_eq (𝕜 := ℝ)
  rw [L.comp_right_fderiv, M.comp_fderiv] at d
  exact DFunLike.congr_fun d v

theorem fderiv_rescale (L : E ≃L[ℝ] F) {f : E → H} {g : F → H}
    (h : ∀ᶠ y in 𝓝 x, g (L y) = c • f y) (v : E) :
    fderiv ℝ g (L x) (L v) = c • fderiv ℝ f x v := /-impl-/ by
  change g ∘ L =ᶠ[𝓝 x] c • f at h
  have d := h.fderiv_eq (𝕜 := ℝ)
  rw [L.comp_right_fderiv, fderiv_const_smul_field] at d
  exact DFunLike.congr_fun d v

variable {f g : E × F → H} {z : E × F} {a b : ℝ}

theorem fderiv_rescale_prod (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, g (a • w.1, b • w.2) = c • f w) (v : E × F) :
    fderiv ℝ g (a • z.1, b • z.2) (a • v.1, b • v.2) = c • fderiv ℝ f z v := /-impl-/
  fderiv_rescale (.prodCongr (.smulLeft (Units.mk0 a ha)) (.smulLeft (Units.mk0 b hb))) h v

theorem fderiv_rescale_snd (ha : a ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, g (w.1, a • w.2) = c • f w) (v : E × F) :
    fderiv ℝ g (z.1, a • z.2) (v.1, a • v.2) = c • fderiv ℝ f z v := /-impl-/ by
  have H := fderiv_rescale_prod (z := z) (g := g) (f := f) (c := c) one_ne_zero ha
  simp only [one_smul] at H
  exact H h v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
