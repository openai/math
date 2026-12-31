module

public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.Analysis.VectorCalculus.FrechetDerivative
public import OAI.Analysis.Calculus.JetBounds.Definition

/-! # Incompressible motions

A bundle for composing smooth label motions, with no chosen start/end.
Used e.g. in Paper I (winding, harmonic synthesis).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section
open scoped ContDiff

namespace VolumePreserving
open scoped FastNormed FastVector

/-- A globally defined smooth time-dependent diffeomorphism of determinant one. -/
structure Motion where
  toFun : ℝ → R3 → R3
  invFun : ℝ → R3 → R3
  left_inv (t : ℝ) (x : R3) : invFun t (toFun t x) = x
  right_inv (t : ℝ) (x : R3) : toFun t (invFun t x) = x
  smooth : ContDiff ℝ ∞ (fun p : ℝ × R3 => toFun p.1 p.2)
  smooth_inv : ContDiff ℝ ∞ (fun p : ℝ × R3 => invFun p.1 p.2)
  det (t : ℝ) (x : R3) : (fderiv ℝ (toFun t) x).det = 1

namespace Motion

instance : CoeFun Motion (fun _ => ℝ → R3 → R3) := ⟨Motion.toFun⟩

variable (F : Motion)

theorem smooth_at (t : ℝ) : ContDiff ℝ ∞ (F t) :=
  F.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem diff (t : ℝ) : Differentiable ℝ (F t) :=
  (F.smooth_at t).differentiable (by simp)

/-- Invert pointwise in time. -/
def symm : Motion where
  toFun := F.invFun
  invFun := F
  left_inv := F.right_inv
  right_inv := F.left_inv
  smooth := F.smooth_inv
  smooth_inv := F.smooth
  det t x := by
    have hi : ContDiff ℝ ∞ (F.invFun t) :=
      F.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have h := det_fderiv_comp (F.diff t _) (hi.differentiable (by simp) x)
    rw [F.det, one_mul, show F t ∘ F.invFun t = id from funext (F.right_inv t), fderiv_id] at h
    exact h.symm.trans LinearMap.det_id

@[simp] theorem symm_apply_apply (t : ℝ) (x : R3) : F.symm t (F t x) = x := F.left_inv t x

@[simp] theorem apply_symm_apply (t : ℝ) (x : R3) : F t (F.symm t x) = x := F.right_inv t x

@[simp] theorem symm_symm : F.symm.symm = F := rfl

/-- Eulerian velocity field. -/
def velocity (t : ℝ) (x : R3) : R3 :=
  deriv (fun s => F s (F.symm t x)) t

/-- Sets outside which every point is fixed throughout the motion. -/
def SupportedIn (s : Set R3) : Prop := ∀ t x, x ∉ s → F t x = x

/-- A motion starting at identity at time `a`, over by time `b`. By default, unit time.
The resting convention simplifies concatenation. -/
structure IsMove (a : ℝ := 0) (b : ℝ := 1) : Prop where
  start : ∀ t ≤ a, F t = id
  stop : ∀ t, b ≤ t → F t = F b

/-- Displacement, as a joint function. -/
def disp (p : ℝ × R3) : R3 := F p.1 p.2 - p.2

/-- For elementary motions: joint Gevrey-2 bounds on the displacement and
inverse displacement. The number `P` accounts for both amplitude and frequency. -/
structure Bound (P : ℝ) : Prop where
  one_le : 1 ≤ P
  fwd (k : ℕ) (p : ℝ × R3) : JetBoundAt k 2 (1 / P) F.disp p P
  bwd (k : ℕ) (p : ℝ × R3) : JetBoundAt k 2 (1 / P) F.symm.disp p P

/-! ## Tangential maps -/

/-- Differential in space. -/
def D (F : Motion) (t : ℝ) (x : R3) : Mat 3 3 := fderiv ℝ (F t) x

/-- Inverse of `D`, also evaluated at the **input point**. -/
def B (F : Motion) (t : ℝ) (x : R3) : Mat 3 3 := F.symm.D t (F t x)

/-! ## Local bounds for highly distorted motions

These are used for compositions of windings as in Paper I, "Derivative bounds
through repeated winding". Keep track at each trajectory of potentially different
bounds for the forward and backward differentials. We include jets on the natural
local balls at each end. A second estimate controls directions transverse to large
stretching at the image.
-/

/-- Bounds for a map on the ball about `x` at the reciprocal forward rate. -/
structure Distortion (F : Motion) (t : ℝ) (x : R3) (P l n : ℝ) : Prop where
  jetNorm_D (k : ℕ) :
    JetBoundOn k 2 (P * l)⁻¹ (F.D t) (Metric.closedBall x (P * l)⁻¹) (P * l)
  jetNorm_B (k : ℕ) :
    JetBoundOn k 2 (P * l)⁻¹ (F.B t) (Metric.closedBall x (P * l)⁻¹) (P * n)

/-- `l` and `n` are forward and backward rates for the trajectory starting at `x`. -/
structure Warp (F : Motion) (t : ℝ) (x : R3) (P l n : ℝ) : Prop where
  one_le : 1 ≤ P
  one_le_l : 1 ≤ l
  one_le_n : 1 ≤ n
  fwd : F.Distortion t x P l n
  bwd : F.symm.Distortion t (F t x) P n l

/-- If testing transverse to the large stretch at the trajectory of `y`,
the forward Jacobian varies on the spatial scale `1/P` in the image,
relative to the forward rate `l` at `x`. In particular this is a comparison
between trajectories, even very close ones. -/
def Cone (F : Motion) (t : ℝ) (x y : R3) (P l : ℝ) : Prop :=
  ∀ v : R3 →L[ℝ] ℝ,
    ‖v.comp (F.D t x - F.D t y)‖ ≤
      max ‖v‖ ‖v.comp (F.D t y)‖ * (P * l) * dist (F t x) (F t y)

end Motion

end VolumePreserving

end

end OAI.Analysis.IncompressibleFlow
