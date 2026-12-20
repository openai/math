module
public import OAI.NumberTheory.HeckeWeil.G.Replicate
public import OAI.NumberTheory.HeckeWeil.G.Gaussian
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
public import OAI.NumberTheory.HeckeWeil.G.Beam
public import OAI.NumberTheory.HeckeWeil.G.Height

/-!
# Isometric repetition

Powers of center points in an appropriately rescaled stage.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR

variable {F : Frame} {P : Type} {ν : P → ℝ}

/-- Embed centered points by repetition and rescaling. -/
abbrev repeatEmb (W : Web F) [CompleteCat W] (n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : c ^ 2 * n = 1) : CEmb W (W.scaled c) (powRecode F n) where
  pt x := scalePt c (powPt x n)
  zero _ := Rescale.ext (zero_powPt n)
  center hx := (center_scalePt ..).mpr (hx.pow n)
  dist hx hy := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [Scaled.dist_eq, Rescale.factor_eq hc, val_scalePt, val_scalePt,
      mul_pow, hx.dist_sq_pow hy, ← mul_assoc, h, one_mul]
  act _ _ _ := Rescale.ext (powPt_act ..)
  ten _ _ := Rescale.ext (powPt_ten ..)

/-- Embed centers by powering into a scaled copy of the stage. -/
abbrev repeatStep [RescaleAPI.{1}] (T : Stage ν) (n : ℕ) {c : ℝ} (hc : 0 < c)
    (h : c ^ 2 * n = 1) : Step T (T.scaled c) where
  r := powRecode T.F n
  gen := repeatEmb T.X n hc h
  loc v := repeatEmb (T.Y v) n hc h
  solar v x _ := Rescale.ext (T.toBare.R_powPt v x n).symm
  height {A} {x} _ := by
    rw [Scaled.height, Rescale.factor_eq hc]
    change _ * T.h (powPt x n) ≤ _
    rw [Stage.h_powPt, ← WT.cast_nat_mul, ← mul_assoc,
      ← WithTop.coe_mul, h, WithTop.coe_one, one_mul]

end OAI.NumberTheory.HeckeWeil.G
