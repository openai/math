module

public import OAI.Analysis.VectorCalculus.PlanarTurns
public import OAI.Analysis.VectorCalculus.CyclicSums
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
import OAI.Analysis.VectorCalculus.Matrix

/-! # The purifier's geometry & glass

See Paper I, “One frequency doubling”; `Basics` for the schedule.

* **Geometry targets.** What the patch of labels we're using should see
  in various strokes; and distortion control even outside the patch.
* **Axes & shears.** Explicit choice of orientations, profiles and
  relabeling operations.
* **Profile estimates** we'll prove (`PlateProof`).
* **Score to draw.** The actual sequence of strokes we'll request; used
  to specify what gets input to the physical analysis. `Optical` is a
  motion availability hypothesis (see `Assemble` for how we'll get it).

## Geometry targets

A `Screen` gives labels in cells on an open set, corresponding via
`label` to physical length labels (unperiodized). Use the *same*
periodic pose motion on the whole interval for a string of loops,
e.g. scrub, or two communications. In cell-domain coordinates
we study the Jacobian `D`, inverse shape `Y` and scaled diffusivity
`var`; in stretched coordinates we study the Jacobian `R`,
which enjoys good bounds through the stroke.

The instantaneous description can have many witnesses at cuts,
even ones with different axes at the same pose. No need to choose
a varying depth measurably. In particular for communications,
`reading` is the mass density including its depth factor;
this function is well-defined *without* having to choose the depth.
We'll integrate it through **all** times. (In terms of normalized
quantities the formula is bleach squared times a controlled readout,
with the low-inverse-amplitude times then contributing negligibly.)
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Real
open scoped FastVector
open VorticityPreparation.LocalizedVorticity Lens

namespace VorticityPreparation.LayerGeneration.Purify

/-- A cell-scale label patch (possibly with periodic covers). -/
structure Screen where
  dom : Set R3
  label : R3 → R3

/-- Geometry cash. -/
abbrev geo (p : TierBudgets) := p.tierBudget 101000

/-- Scale of the largest principal component of `Y` (square for diffusivity). -/
def bleach (p : TierBudgets) (h : ℝ) (q : Depth) := (p.V * h * q.d)⁻¹

def aim (O : Axes) (i : Fin 3) := O (unitVec i)

namespace Screen

variable (s : Screen)

def place (F : Motion) (t : ℝ) : R3 → R3 := F t ∘ s.label

def D (F : Motion) (t : ℝ) (X : R3) : Mat 3 3 := fderiv ℝ (s.place F t) X

def Y (p : TierBudgets) (F : Motion) (t : ℝ) (X : R3) : Mat 3 3 :=
  p.V⁻¹ • (s.D F t X).inverse

def var (p : TierBudgets) (F : Motion) (t : ℝ) (X : R3) : Mat 3 3 :=
  s.Y p F t X * transp (s.Y p F t X)

def cov (p : TierBudgets) (F : Motion) (a b : ℝ) (X : R3) : Mat 3 3 :=
  ∫ t in a..b, s.var p F t X

/-- Rotated component of diffusivity. -/
def gram (p : TierBudgets) (O : Axes) (F : Motion) (t : ℝ) (X : R3) (i j : Fin 3) : ℝ :=
  dot (aim O i) (s.var p F t X (aim O j))

def power {p : TierBudgets} (k : Setting p) (O : Axes) (F : Motion) (t : ℝ) (X : R3) : ℝ :=
  k.N0 * s.gram p O F t X 0 0

def reading {p : TierBudgets} (k : Setting p) (O : Axes) (F : Motion) (t : ℝ) (X : R3) : ℝ :=
  let g := s.gram p O F t X
  k.N0 * (g 0 0 - (g 0 1) ^ 2 / g 1 1)

/-- Change from stretched variations to cell coordinate variations. -/
def lift (h : ℝ) (q : Depth) : Mat 3 3 := h⁻¹ • q.stretch

def R (h : ℝ) (q : Depth) (F : Motion) (t : ℝ) (X : R3) : Mat 3 3 :=
  s.D F t X * lift h q

/-- Common estimates. -/
structure View (p : TierBudgets) (h : ℝ) (F : Motion) (t : ℝ) (q : Depth) : Prop where
  ordered : q.Ordered
  det_axes : q.axes.toLinearMap.det = 1
  jac : ∀ X ∈ s.dom, ∀ k, JetBoundAt k 2 (geo p)⁻¹
    (fun v => s.R h q F t (X + lift h q v)) 0 (geo p)
  inv : ∀ X ∈ s.dom, ∀ k, JetBoundAt k 2 (geo p)⁻¹
    (fun v => (s.R h q F t (X + lift h q v)).inverse) 0 (geo p)
  global (x : R3) : ∃ l n, l ≤ q.m ∧ n ≤ q.m ∧ l * n = q.m / q.d ∧
    F.Warp t x (geo p) l n ∧
    (x ∈ s.label '' s.dom → l = q.m) ∧
    ∀ X ∈ s.dom, F.Cone t x (s.label X) (geo p) l

/-- One of the heat intervals (possibly within a scrub). -/
structure Heat (p : TierBudgets) (h : ℝ) (O : Axes) (K : ℝ) (F : Motion) (a b : ℝ) : Prop where
  view : ∀ t ∈ Icc a b, ∃ q : Depth,
    s.View p h F t q ∧ q.axes = O ∧
    K * bleach p h q ≤ geo p ∧ h * q.m ≤ p.V ^ (-0.03 : ℝ) ∧
    q.e / q.d ≤ p.V ^ (0.05 : ℝ)

  cal : ∀ X ∈ s.dom, ‖K ^ 2 • s.cov p F a b X - outer (aim O 0) (aim O 0)‖ ≤ p.V ^ (-0.02 : ℝ)
  clock : ∃ f : ℝ → ℝ, f a = 0 ∧ f b = 1 ∧ ContinuousOn f (Icc a b) ∧
    MonotoneOn f (Icc a b) ∧ ∀ X ∈ s.dom, ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ z,
    (geo p)⁻¹ * (K ^ 2)⁻¹ * (f v - f u) * (dot z (aim O 0)) ^ 2 ≤
      dot z (s.cov p F u v X z)
  -- Idle time for the final heat
  park : ∀ t ∈ Icc ((a + b) / 2) b, F t = id

/-- Communication interval in orientation `O`.
Low inverse amplitude OR longitudinal refinement. Sharp budget `p.hard`:
the ratio of integrated power to mass target will indeed be absolutely
bounded in our construction; recording this upper bound suffices
(see `Basics`). -/
structure Comm {p : TierBudgets} (k : Setting p) (O : Axes) (F : Motion) (a b : ℝ) : Prop where
  view : ∀ t ∈ Icc a b, ∃ q : Depth,
    s.View p k.h F t q ∧ q.axes = O ∧
    bleach p k.h q ≤ geo p * p.b ∧ k.h * q.m ≤ p.V ^ (-0.25 : ℝ) ∧
    q.e / q.d ≤ p.V ^ (0.271 : ℝ) ∧
    ((p.V ^ (0.255 : ℝ) ≤ q.e / q.d ∧ q.e ≤ p.V ^ (-0.05 : ℝ)) ∨
      bleach p k.h q ≤ p.b * p.V ^ (-0.004 : ℝ))
  cal : ∀ X ∈ s.dom, |(∫ t in a..b, s.reading k O F t X) - k.μ| ≤ k.μ * p.V ^ (-0.001 : ℝ)
  power : ∀ X ∈ s.dom, (∫ t in a..b, s.power k O F t X) ≤ p.hard * k.μ

/-- A half of a shear, pitch `pitch` in cells. -/
def Limb (p : TierBudgets) (h : ℝ) (O : Axes) (pitch : ℝ) (F : Motion) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ q : Depth,
    s.View p h F t q ∧ q.axes = O ∧ q.d = q.e ∧ h * pitch * q.m ≤ geo p

end Screen

/-- Cartesian work screen. -/
def cart (p : TierBudgets) (h : ℝ) : Screen where
  dom := ball 0 (p.tierBudget 41000 / h)
  label x := h • x

/-- Bent port. -/
def port (h δ : ℝ) (bend : Motion) : Screen where
  dom := {x | (h / δ) • x ∈ VortexWinding.tube 0.25 0.25}
  label x := bend 1 (δ • VortexWinding.volumeCoordinates ((h / δ) • x))

/-- Profile pair, in cells. -/
def yaw (O : Axes) (pitch : ℝ) (u v : ℝ → ℝ) (X : R3) :=
  let z := O.symm X 2 / pitch
  X + (u z • aim O 0 + v z • aim O 1)

/-- Second-half frame in shear: rebase to terminal labels. -/
def returning (F : Motion) (z : ℝ) :=
  (F.symm.freeze z).trans F

def cut (a z : ℝ) := a + (3 / 5) * (z - a)

/-! ## Axes -/

def axisX : Axes := .refl ℝ R3
def axisY : Axes := Coil.spinZ (1 / 4)
def axisZ : Axes := cyc3

/-- Communication orientation. -/
def axisTalk (s : Bool) : Axes := Coil.spinZ (if s then 1 / 8 else 3 / 8)

/-- x shear with y longitude. -/
def axisTilt : Axes := Coil.spin (-(1 / 4))

@[simp] lemma aim_x (i) : aim axisX i = unitVec i := rfl
@[simp] lemma aim_z (i) : aim axisZ i = unitVec (i - 1) := cyc3_unitVec _

lemma axisY_apply (X : R3) : axisY X = !₂[-X 1, X 0, X 2] := by
  rw [axisY, Coil.spinZ_apply, show 2 * π * (1 / 4) = π / 2 by ring]
  simp

@[simp] lemma aim_y_zero : aim axisY 0 = unitVec 1 := by
  rw [aim, axisY_apply]; ext i; fin_cases i <;> simp

@[simp] lemma aim_y_one : aim axisY 1 = -unitVec 0 := by
  rw [aim, axisY_apply]; ext i; fin_cases i <;> simp

@[simp] lemma aim_y_two : aim axisY 2 = unitVec 2 := by
  rw [aim, axisY_apply]; ext i; fin_cases i <;> simp

lemma axisTilt_apply (X : R3) : axisTilt X = !₂[X 0, X 2, -X 1] := by
  rw [axisTilt, Coil.spin_apply, show 2 * π * (-(1 / 4)) =
    -(π / 2) by ring, Real.cos_neg, Real.sin_neg]
  simp

lemma axisTalk_apply (s) (X : R3) :
    axisTalk s X = !₂[-face s * (√2)⁻¹ * X 0 - (√2)⁻¹ * X 1,
      (√2)⁻¹ * X 0 + -face s * (√2)⁻¹ * X 1, X 2] := by
  rw [axisTalk, Coil.spinZ_apply, show (√2)⁻¹ = √2 / 2 by field_simp; simp]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show 2 * π * (3 / 8) = π - π / 4 by ring]
    simp [face]
  · rw [show 2 * π * (1 / 8) = π / 4 by ring]
    simp [face]

@[simp] lemma aim_talk_zero (s) : aim (axisTalk s) 0 = qaxis s := by
  rw [aim, axisTalk_apply, qaxis]
  ext i; fin_cases i <;> simp
  exact mul_comm ..

@[simp] lemma aim_talk_one (s) : aim (axisTalk s) 1 = -paxis s := by
  rw [aim, axisTalk_apply, paxis]
  ext i; fin_cases i <;> simp
  exact mul_comm ..

@[simp] lemma aim_talk_two (s) : aim (axisTalk s) 2 = unitVec 2 := by
  rw [aim, axisTalk_apply]
  ext i; fin_cases i <;> simp

lemma det_axisX : axisX.toLinearMap.det = 1 := LinearMap.det_id
lemma det_axisY : axisY.toLinearMap.det = 1 := Coil.det_spinZ _
lemma det_axisZ : axisZ.toLinearMap.det = 1 := det_cyc3
lemma det_axisTalk (s) : (axisTalk s).toLinearMap.det = 1 := Coil.det_spinZ _

lemma dot_aim (O : Axes) (i) (v : R3) : dot v (aim O i) = O.symm v i := by
  rw [← dot_unitVec_right (O.symm v) i]
  simpa only [dot_eq_inner, aim, LinearIsometryEquiv.apply_symm_apply] using O.inner_map_map
    (O.symm v) (unitVec i)

lemma aim_tilt0 : aim axisTilt 0 = unitVec 0 := by
  rw [aim, axisTilt_apply]; ext i; fin_cases i <;> simp

lemma aim_tilt1 : aim axisTilt 1 = -unitVec 2 := by
  rw [aim, axisTilt_apply]; ext i; fin_cases i <;> simp

lemma aim_tilt2 : aim axisTilt 2 = unitVec 1 := by
  rw [aim, axisTilt_apply]; ext i; fin_cases i <;> simp

/-! ## Period-one shear profiles -/

/-- Cut on a plateau, with margin .01. -/
def lpCut (a b x : ℝ) : ℝ :=
  smoothTransition (1 + 100 * (x - a)) * smoothTransition (1 + 100 * (b - x))

namespace Plate

def rawMask (t : ℝ) := (lpCut 0.19 0.42 t + lpCut 0.68 0.92 t) * t
def rawTilt (t : ℝ) := (lpCut 0.60 0.90 t - lpCut 0.10 0.41 t) * t
def rawSlide := lpCut 0.28 0.8
def rawF (t : ℝ) := -lpCut 0.3 0.6 t
def rawG (t : ℝ) := lpCut 0.55 0.85 t * t

end Plate

def maskProfile (x : ℝ) := Plate.rawMask (Int.fract (x - 0.2))
def tiltProfile (x : ℝ) := Plate.rawTilt (Int.fract x)
def slideProfile (x : ℝ) := Plate.rawSlide (Int.fract x)
def ampF (x : ℝ) := Plate.rawF (Int.fract x)
def ampG (x : ℝ) := Plate.rawG (Int.fract x)

/-! ## Shear map and Jacobian, at a given longitude -/

namespace Shear

variable (g : Shear) {p : TierBudgets}

def axis : Axes := match g with
  | .amplify false => axisX
  | _ => axisTilt

def pitch (p : TierBudgets) : ℝ := match g with
  | .amplify .. => p.ampFreq⁻¹
  | _ => p.stripe

def coord : Fin 3 := match g with
  | .amplify odd => tx odd
  | _ => 1

variable (s : Setting p)

def u (t : ℝ) : ℝ := match g with
  | .mask => p.stripe * maskProfile t
  | .tilt odd => p.stripe * face odd * tiltProfile t
  | .amplify _ => ampG t / p.ampFreq
  | .slide => -(p.pilotDist / s.h) * slideProfile t

def v (t : ℝ) : ℝ := match g with
  | .amplify odd => face odd * (s.A / p.ampFreq) * ampF t
  | _ => 0

def jump (X : R3) : R3 := match g with
  | .amplify odd =>
    (ampG (p.ampFreq * X (tx odd)) / p.ampFreq) • unitVec 0 +
    ((s.A / p.ampFreq) * ampF (p.ampFreq * X (tx odd))) • unitVec (rx odd)
  | _ => g.u s (X 1 / p.stripe) • unitVec 0

def back (X : R3) : R3 := X - g.jump s X

def slope (X : R3) : R3 := match g with
  | .mask => deriv maskProfile (X 1 / p.stripe) • unitVec 0
  | .tilt odd => (face odd * deriv tiltProfile (X 1 / p.stripe)) • unitVec 0
  | .amplify odd =>
    deriv ampG (p.ampFreq * X (tx odd)) • unitVec 0 +
    (s.A * deriv ampF (p.ampFreq * X (tx odd))) • unitVec (rx odd)
  | .slide => (-(p.pilotDist / s.h) / p.stripe *
             deriv slideProfile (X 1 / p.stripe)) • unitVec 0

def jac (sgn : ℝ) (X : R3) : Mat 3 3 :=
  1 + sgn • outer (g.slope s X) (unitVec g.coord)

/-- Vorticity (true) or impulse (false). -/
def mat (vort : Bool) (X : R3) : Mat 3 3 :=
  if vort then g.jac s 1 X else transp (g.jac s (-1) X)

end Shear

def Setting.relabel {p : TierBudgets} (s : Setting p) (l : Shear) (vort : Bool) (f : R3 → C3) :
    R3 → C3 :=
  fun X => ofRealMat ℂ (l.mat s vort X) (f (l.back s X))

/-! ## Shear properties -/

namespace Shear

variable (g : Shear) {p : TierBudgets} (s : Setting p) (X : R3)

lemma det_axis : g.axis.toLinearMap.det = 1 := by
  unfold axis
  split
  · exact det_axisX
  · exact Coil.det_spin _

@[simp] lemma coord_ne : g.coord ≠ 0 := by
  unfold coord
  split
  · unfold tx; split <;> decide
  · decide

private lemma amplify_coord_ne_rx (odd) : (amplify odd).coord ≠ rx odd := by
  cases odd <;> decide

@[simp] lemma jump_coord : g.jump s X g.coord = 0 := by
  cases g <;> simp [jump, amplify_coord_ne_rx]

@[simp] lemma slope_coord : g.slope s X g.coord = 0 := by
  cases g <;> simp [slope, amplify_coord_ne_rx]

variable {g X} {Y : R3}

lemma jump_congr (h : X g.coord = Y g.coord) : g.jump s X = g.jump s Y := by
  cases g <;> simp only [coord] at h <;> simp only [jump, h]

lemma slope_congr (h : X g.coord = Y g.coord) : g.slope s X = g.slope s Y := by
  cases g <;> simp only [coord] at h <;> simp only [slope, h]

lemma mat_congr (b : Bool) (h : X g.coord = Y g.coord) : g.mat s b X = g.mat s b Y := by
  simp only [mat, jac, slope_congr s h]

variable (g X)

@[simp] lemma back_coord : g.back s X g.coord = X g.coord := by
  simp [back]

@[simp] lemma back_jump : g.back s (X + g.jump s X) = X := by
  rw [back, jump_congr (X := X + _) (Y := X) s (by simp), add_sub_cancel_right]

lemma jump_back : g.back s X + g.jump s (g.back s X) = X := by
  rw [jump_congr s (g.back_coord ..), back, sub_add_cancel]

lemma jac_apply (r : ℝ) (v : R3) :
    g.jac s r X v = v + r • (v g.coord • g.slope s X) := by
  simp [jac, outer_apply]

lemma jac_mul (r : ℝ) :
    g.jac s (-r) X * g.jac s r X = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  simp [jac_apply]

lemma aim_two : aim g.axis 2 = unitVec g.coord := by
  cases g
  case amplify odd =>
    cases odd
    · rfl
    · exact aim_tilt2
  all_goals exact aim_tilt2

lemma longitude : g.axis.symm X 2 = X g.coord := by
  rw [← dot_aim, aim_two, dot_unitVec_right]

lemma yaw_eq :
    yaw g.axis (g.pitch p) (g.u s) (g.v s) X = X + g.jump s X := by
  simp only [yaw, longitude]
  cases g
  case amplify odd =>
    cases odd <;>
      simp [axis, coord, pitch, jump, u, v, face, tx, rx, aim_tilt0, aim_tilt1,
        show ∀ y : ℝ, y * p.ampFreq = p.ampFreq * y from fun _ => mul_comm ..]
  all_goals simp [jump, v, coord, pitch, axis, aim_tilt0]

end Shear

/-! ## Profile estimates

The period-one shapes get absolute bounds (`Stencil`). At deployment
scale (`Plates`) pull the cost through the jump and its Jacobian.
The latter cost has a potentially large factor (`Shear.surge`).
For both impulse and curl we may use the *same* bound on all the
jets of the transported matrix.
-/

/-- Around a row center, modulo one. -/
def OnRows (r : ℝ) (x : ℝ) : Prop :=
  ∃ j : ℤ, |x - j - dataRow| ≤ r ∨ ∃ b, |x - j - pilotRow b| ≤ r

/-- Printable in the given radius and amplitude budget. -/
structure Engraving (r A : ℝ) (f : ℝ → ℝ) : Prop where
  per : Function.Periodic f 1
  jet (k x) : JetBoundAt k 2 r f x A

abbrev Stamp (C : ℝ) := Engraving C⁻¹ C
abbrev Ink (p : TierBudgets) (h : ℝ) := Engraving (p.tierBudget 70000)⁻¹ (p.tierBudget 40000 / h)

/-- Fixed profile bounds and shapes. Safety: around every phase get a slope-one
mask or slope ±1 tilt throughout the neighborhood, of radius 1/100. -/
structure Stencil (C : ℝ) : Prop where
  big : 2 ≤ C
  mask : Stamp C maskProfile
  tilt : Stamp C tiltProfile
  slide : Stamp C slideProfile
  f : Stamp C ampF
  g : Stamp C ampG

  mask_zero {x : ℝ} : OnRows 0.04 x → maskProfile x = 0
  tilt_lo {x : ℝ} (j : ℤ) : x - j ∈ Icc 0.10 0.41 → tiltProfile x = -(x - j)
  tilt_hi {x : ℝ} (j : ℤ) : x - j ∈ Icc 0.60 0.90 → tiltProfile x = x - j
  slide_data {x : ℝ} (j : ℤ) : |x - j - dataRow| ≤ 0.04 → slideProfile x = 0
  slide_pilot {x : ℝ} (j : ℤ) (b) : |x - j - pilotRow b| ≤ 0.04 → slideProfile x = 1
  slide_unit (x) : slideProfile x ∈ Icc 0 1
  safety (x) :
    (∃ b, ∀ y, |y - x| ≤ 0.01 → tiltProfile y = tiltProfile x + face b * (y - x)) ∨
    (∀ y, |y - x| ≤ 0.01 → maskProfile y = maskProfile x + (y - x))

  f_left {x : ℝ} : x ∈ Icc 0 0.2 → ampF x = 0
  f_mid {x : ℝ} : x ∈ Icc 0.3 0.6 → ampF x = -1
  f_right {x : ℝ} : x ∈ Icc 0.7 1 → ampF x = 0
  g_lo {x : ℝ} : x ∈ Icc 0 0.5 → ampG x = 0
  g_hi {x : ℝ} : x ∈ Icc 0.55 0.85 → ampG x = x

variable {p : TierBudgets}

/-- Shear slope loss. -/
def Shear.surge (g : Shear) (s : Setting p) : ℝ := match g with
  | .amplify _ => s.A
  | .slide => p.pilotDist / s.h / p.stripe
  | _ => 1

/-- Sharply bounded shear data for the amplifier and sorter analysis. -/
structure Plates (s : Setting p) (C : ℝ) : Prop extends Stencil C where
  pitch (g : Shear) : g.pitch p ∈ Icc (p.tierBudget 225000)⁻¹ (p.V ^ (0.26 : ℝ))
  ink (g : Shear) : Ink p s.h (g.u s) ∧ Ink p s.h (g.v s)

  fwd (g : Shear) (X) : HasFDerivAt (fun Y => Y + g.jump s Y) (g.jac s 1 X) X
  bwd (g : Shear) (X) : HasFDerivAt (g.back s) (g.jac s (-1) X) X

  surge (g : Shear) : 1 ≤ g.surge s
  mat (g : Shear) (b k X) :
    JetBoundAt k 2 (g.pitch p / C) (g.mat s b) X (C * g.surge s)

  tiny (odd X) : ‖(Shear.amplify odd).jump s X‖ ≤ p.κ ^ (-1.5 : ℝ)
  short {g : Shear} : g ≠ .slide → ∀ X, ‖g.jump s X‖ ≤ p.V ^ (0.26 : ℝ)
  shift (g : Shear) (X) : ‖g.jump s X‖ ≤ p.pilotDist / s.h

/-! ## Score to draw

Aiming at a list of interval guarantees (`Op.Shows`) for insertion
between other operations, with two for a shear.
-/

def oneThird (a z : ℝ) := a + (z - a) / 3
def twoThirds (a z : ℝ) := z - (z - a) / 3

/-- One or several consecutive stroke intervals in the current frame.
`F` is the periodic motion. -/
def Op.Shows (o : Op) (s : Setting p) (S : Screen) (F : Motion)
    (a z : ℝ) : Prop :=
  match o with
  | .scrub =>
    S.Heat p s.h axisZ p.scrubB F a (oneThird a z) ∧
    S.Heat p s.h axisX p.scrubK F (oneThird a z) (twoThirds a z) ∧
    S.Heat p s.h axisY p.scrubB F (twoThirds a z) z
  | .heat | .finish =>
    S.Heat p s.h axisY p.scrubB F a z
  | .talk =>
    S.Comm s (axisTalk false) F a ((a + z) / 2) ∧
    S.Comm s (axisTalk true) F ((a + z) / 2) z
  | .shear g => S.Limb p s.h g.axis (g.pitch p) F a z

def Op.seat (o : Op) (p : TierBudgets) : ℝ :=
  if o = .finish then p.tierBudget 33000 else p.tierBudget 45000

def Op.screen (o : Op) (s : Setting p) (d : Screen) : Screen :=
  if o = .finish then d else cart p s.h

/-- An operation is performed by a motion on the whole space; score its
periodization on the designated screen. Loop unless shear; in the latter
case switches labels by the shear and has the geometry for outgoing
(initial labels) and returning (final labels) heat/distortion analysis. -/
structure Op.Written (o : Op) (s : Setting p) (d : Screen) (b : Booth)
    (G : Motion) (a z : ℝ) : Prop where
  event : (b.budget (o.seat p)).Event a z G
  loop : (∀ g, o ≠ .shear g) →
    G z = id ∧ o.Shows s (o.screen s d) (G.per b.L) a z
  shear (g) : o = .shear g →
    o.Shows s (cart p s.h) (G.per b.L) a (cut a z) ∧
    o.Shows s (cart p s.h) (returning (G.per b.L) z) (cut a z) z ∧
    ∀ X ∈ (cart p s.h).dom,
      (G.per b.L) z (s.h • X) = s.h • (X + g.jump s X)

/-- A motion has the operations written into its velocity. -/
def Stage.Read (g : Stage) (s : Setting p) (d : Screen) (b : Booth) (F : Motion) :=
  ∀ k o, g.ops[k]? = some o →
  ∃ G, o.Written s d b G (g.time p k) (g.time p (k + 1)) ∧
    EqOn F.velocity G.velocity (Icc (g.time p k) (g.time p (k + 1)))

/-- The entire path has been drawn, including exit. -/
structure Drawing (s : Setting p) (d : Screen) (b : Booth) (F : Motion) : Prop where
  event : (b.budget (p.tierBudget 45000)).Event 0.18 0.2 F
  read {g : Stage} : g.Valid p → g.Read s d b F

/-- Program guarantee: assuming the shear template estimates, get all
the drawings. The cell size chooses the setting; motion can still be
adjusted afterwards for the bend of a final port. -/
def Optical (p : TierBudgets) (b : Booth) :=
  (∀ s : Setting p, LegalPath s → Plates s p.hard) →
  ∀ {h}, PitchOK p h →
    ∃ s : Setting p, s.h = h ∧ LegalPath s ∧
      ∀ δ (bend : Motion), δ ∈ Icc (p.tierBudget 30500)⁻¹ (p.tierBudget 30500) →
      bend.IsMove → bend.Bound (p.tierBudget 31000) →
      bend.SupportedIn (closedBall 0 (p.tierBudget 31000)) →
      ∃ F, Drawing s (port h δ bend) b F

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
