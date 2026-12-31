module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

/-!
# Equivalence of Cartesian and chamber equations

`CovAPI`: the geometric identities allowing use of the wave solvers
for metrics in either of two chambers (or other local charts).
In particular

* the chamber reduced residual is the Cartesian reduced residual
  expressed in new coordinates and multiplied by the feed matrix;
* at calibration the same equivalence holds for linearizations.
  Calibration here means setting stress and target offsets so both
  constraint and reduced equation hold.

This works at the natural regularity of the differential identities
themselves (no extra derivative for linearization). Analytic uses often
have higher regularity but differ between applications.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Matrix
open Render (VField grav gravLin divert)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

def lensParam (φ : VField) (ℓ : X4 → ℝ) (d a : VField) (w : Fabric) :
    X4 → Param :=
  params (lensS φ d a) (fun y => 2 * ℓ y) (lensStress φ w) 0

def lensL (φ : VField) (ℓ : X4 → ℝ) (g : Fabric) (y : X4) : N :=
  coatMat (lensJ φ ℓ y) (g (φ y))

def lensM (φ : VField) (ℓ : X4 → ℝ) (g : Fabric) (y : X4) : N :=
  feedMat (lensX φ y) (lensU φ ℓ g y)

/-- Regular camera at a point. No assumption of calibration. -/
structure LensAt (k : ℕ∞ω) (φ : VField) (ℓ : X4 → ℝ) (g : Fabric) (y : X4) : Prop where
  ne : φ y ≠ 0
  sliced : Sliced (pull (mat (g (φ y))) (lensJ φ ℓ y))
  chart : ContDiffAt ℝ (k + 1) φ y
  scale : ContDiffAt ℝ k ℓ y
  metric : ContDiffAt ℝ k g (φ y)

class CovAPI : Prop where
  lens_C {φ ℓ g y} (H : LensAt 1 φ ℓ g y) (d a w) :
      C (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y) =
        lensCov φ (gau d g + a) y

  lens_B {φ ℓ g y} (H : LensAt 1 φ ℓ g y) (d a w)
      {c} (hc : ContDiffAt ℝ 1 c (φ y)) :
      B (lensParam φ ℓ d a w y, lensU φ ℓ g y) (j1 (lensCov φ c) y) =
        lensStress φ (cut d g c) y

  lens_D {φ ℓ g y} (H : LensAt 1 φ ℓ g y) (d a w)
      {f} (hf : ContDiffAt ℝ 1 f (φ y)) :
      D (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y) (j1 (lensStress φ f) y) =
        |(lensX φ y).det| • ((lensX φ y)⁻¹ *ᵥ divert g f (φ y))

  lens_resid {φ ℓ g y} (H : LensAt 2 φ ℓ g y)
      {d a} (hd : ContDiffAt ℝ 1 d (φ y)) (ha : ContDiffAt ℝ 1 a (φ y)) (w) :
      form.resid (lensParam φ ℓ d a w y, j2 (lensU φ ℓ g) y) =
        lensM φ ℓ g y *ᵥ (res d a g (φ y) - w (φ y))

  lens_dC {φ ℓ g y} (H : LensAt 1 φ ℓ g y) (d a w)
      {h} (hh : ContDiffAt ℝ 1 h (φ y)) :
      fderiv ℝ C (lensParam φ ℓ d a w y, j1 (lensU φ ℓ g) y)
          (0, j1 (fun z => lensL φ ℓ g z *ᵥ h (φ z)) y) =
        lensCov φ (lin d g h) y

  lens_C_zero {φ ℓ g y} (H : LensAt 1 φ ℓ g y) (d w) :
      C (lensParam φ ℓ d (-gau d g) w y, j1 (lensU φ ℓ g) y) = 0

  lens_resid_zero {φ ℓ g y} (H : LensAt 2 φ ℓ g y)
      {d} (hd : ContDiffAt ℝ 1 d (φ y)) :
      form.resid (lensParam φ ℓ d (-gau d g) (grav g) y, j2 (lensU φ ℓ g) y) = 0

  lens_band {φ ℓ g y} (H : LensAt 2 φ ℓ g y)
      {d} (hd : ContDiffAt ℝ 1 d (φ y)) {h} (hh : ContDiffAt ℝ 2 h (φ y)) :
      (form.lin (lensParam φ ℓ d (-gau d g) (grav g) y, j2 (lensU φ ℓ g) y)).resid
          (j2 (fun z => lensL φ ℓ g z *ᵥ h (φ z)) y) =
        lensM φ ℓ g y *ᵥ band d g h (φ y)

  lens_grav {φ ℓ g y} (H : LensAt 2 φ ℓ g y) :
      lensStress φ (grav g) y =
        ein 0 (j2 (fun z => phys (2 * ℓ z) (lensU φ ℓ g z)) y)

  lens_gravLin {φ ℓ g y} (H : LensAt 2 φ ℓ g y) {h} (hh : ContDiffAt ℝ 2 h (φ y)) :
      lensStress φ (gravLin g h) y =
        fderiv ℝ (ein 0) (j2 (fun z => phys (2 * ℓ z) (lensU φ ℓ g z)) y)
          (j2 (fun z => vary (2 * ℓ z) (lensU φ ℓ g z) (lensL φ ℓ g z *ᵥ h (φ z))) y)

  lens_putAt {k b g y} (hk : k ≤ ∞) (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ k g (putAt b y)) :
    LensAt k (putAt b) (fun z => z 0) g y

export CovAPI (lens_putAt)

namespace LensAt

export CovAPI (lens_C lens_B lens_D lens_resid lens_dC lens_C_zero lens_resid_zero lens_band
  lens_grav lens_gravLin)

end LensAt

variable [CovAPI] {b : Bool} {y : X4} {g : Fabric}

theorem out_C (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 1 g (putAt b y))
    (d a w) :
    C (outParam b d a w y, j1 (outU b g) y) =
      lensCov (putAt b) (gau d g + a) y :=
  (lens_putAt (by decide) hs hg).lens_C d a w

theorem out_B (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 1 g (putAt b y))
    (d a w)
    {c} (hc : ContDiffAt ℝ 1 c (putAt b y)) :
    B (outParam b d a w y, outU b g y) (j1 (lensCov (putAt b) c) y) =
      lensStress (putAt b) (cut d g c) y :=
  (lens_putAt (by decide) hs hg).lens_B d a w hc

theorem out_D (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 1 g (putAt b y))
    (d a w)
    {f} (hf : ContDiffAt ℝ 1 f (putAt b y)) :
    D (outParam b d a w y, j1 (outU b g) y) (j1 (lensStress (putAt b) f) y) =
      |(lensX (putAt b) y).det| • ((lensX (putAt b) y)⁻¹ *ᵥ divert g f (putAt b y)) :=
  (lens_putAt (by decide) hs hg).lens_D d a w hf

theorem out_resid (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 2 g (putAt b y))
    {d a} (hd : ContDiffAt ℝ 1 d (putAt b y)) (ha : ContDiffAt ℝ 1 a (putAt b y)) (w) :
    form.resid (outParam b d a w y, j2 (outU b g) y) =
      outM b g y *ᵥ (res d a g (putAt b y) - w (putAt b y)) :=
  (lens_putAt (by decide) hs hg).lens_resid hd ha w

theorem out_dC (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 1 g (putAt b y))
    (d a w)
    {h} (hh : ContDiffAt ℝ 1 h (putAt b y)) :
    fderiv ℝ C (outParam b d a w y, j1 (outU b g) y)
        (0, j1 (fun z => outL b g z *ᵥ h (putAt b z)) y) =
      lensCov (putAt b) (lin d g h) y :=
  (lens_putAt (by decide) hs hg).lens_dC d a w hh

theorem out_C_zero (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 1 g (putAt b y))
    (d w) :
    C (outParam b d (-gau d g) w y, j1 (outU b g) y) = 0 :=
  (lens_putAt (by decide) hs hg).lens_C_zero d w

theorem out_resid_zero (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 2 g (putAt b y))
    {d} (hd : ContDiffAt ℝ 1 d (putAt b y)) :
    form.resid (outParam b d (-gau d g) (grav g) y, j2 (outU b g) y) = 0 :=
  (lens_putAt (by decide) hs hg).lens_resid_zero hd

theorem out_band (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 2 g (putAt b y))
    {d} (hd : ContDiffAt ℝ 1 d (putAt b y)) {h} (hh : ContDiffAt ℝ 2 h (putAt b y)) :
    (outP b g d y).resid
        (j2 (fun z => outL b g z *ᵥ h (putAt b z)) y) =
      outM b g y *ᵥ band d g h (putAt b y) :=
  (lens_putAt (by decide) hs hg).lens_band hd hh

theorem out_grav (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 2 g (putAt b y)) :
    stressMat (lensX (putAt b) y) *ᵥ grav g (putAt b y) =
      ein 0 (j2 (fun z => phys (sigma z) (outU b g z)) y) :=
  (lens_putAt (by decide) hs hg).lens_grav

theorem out_gravLin (hs : Sliced (gout b g y)) (hg : ContDiffAt ℝ 2 g (putAt b y))
    {h} (hh : ContDiffAt ℝ 2 h (putAt b y)) :
    stressMat (lensX (putAt b) y) *ᵥ gravLin g h (putAt b y) =
      fderiv ℝ (ein 0) (j2 (fun z => phys (sigma z) (outU b g z)) y)
        (j2 (fun z => vary (sigma z) (outU b g z) (outL b g z *ᵥ h (putAt b z))) y) :=
  (lens_putAt (by decide) hs hg).lens_gravLin hh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
