module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Grating
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Central DAC operators

Contract for comparison with the actual DAC machine. Only the positive TT scalar is
used. We need both **power estimates** (smoothing, literal locality) and **ordinary**
ones (operator norm, calibration near the origin).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

/-- Scalar profile in width labels, e.g. positive helicity or payload. -/
abbrev Scalar := X 3 → ℂ

/-- One axis of the Gaussian calibration target. -/
def axisBlur (w : ℝ) (i : Fin 3) (f : Scalar) : Scalar :=
  fun x => ∫ t : ℝ, Real.exp (-Real.pi * t ^ 2) • f (x + (w * t) • axis (X 3) i)

/-- Calibration target. The order here matches the hardware composition. -/
def gauss (w : ℝ) (f : Scalar) : Scalar :=
  axisBlur w 1 (axisBlur w 0 (axisBlur w 2 f))

/-- Central operators supplied by DAC hardware.

Think `pre` as smoothing into the grating and `post` as blurring before payload
delivery. The return paths are monomial in the pre-smoothed signal; the output path
has a linear column followed by a tilt and then post-smoothing.
-/
structure Central where
  pre : Scalar →ₗ[ℂ] Scalar
  post : Scalar →ₗ[ℂ] Scalar
  coeff : Fin grating.n → Scalar
  weight : Scalar

namespace Central

def term (S : Central) (j : Fin grating.n) (f : Scalar) : Scalar :=
  fun x => S.coeff j x * S.pre f x ^ grating.power j

def column (S : Central) (f : Scalar) : Scalar :=
  fun x => S.weight x * S.pre f x

/-- Central return with grating shifted by center `c`. -/
def ret [Epoch] [Cur] (S : Central) (c : X 3) (f : Scalar) : Scalar :=
  fun x => ∑ j, grate j (x - c) * S.term j f x

variable [Epoch]

/-- A smoother of cap `d`: sends unit inputs to that cap, has literal reach
at that scale (with subpower allowance), ordinary sup bound, and Gaussian
calibration near the origin (tested even against rough bounded continuous inputs). -/
structure Smoother (d : ℝ) (L : ℋ (Scalar →ₗ[ℂ] Scalar)) : Prop where
  smooth (f : ℋ Scalar) : Ev (Continuous f) → Ep.K.Pays 0 f → Ep.K.Rapid d 0 (L f)
  reach : ∃ r : ℋ ℝ, Ev (0 ≤ r) ∧ Ep.K.Bd (-d) r ∧ Ev (∀ (f g : Scalar) x,
    (∀ y, dist y x ≤ r → f y = g y) → L f x = L g x)
  bound : Ev (∀ (f : Scalar) (b : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ b) →
    ∀ x, ‖L f x‖ ≤ 2 * b)
  near (x : ℋ (X 3)) (f : ℋ Scalar) : Cv x 0 → Ev (Continuous f) →
    (∃ b : ℝ, Ev (∀ y, ‖f y‖ ≤ b)) →
    Cv (L f x - gauss (Ep.K.val ^ (-d)) f x) 0

/-- Contract: smoother bounds as well as variable weights of cap zero,
calibrated near the origin. -/
structure Good (S : ℋ Central) : Prop where
  pre : Smoother Ep.m S.pre
  post : Smoother M S.post
  coeff (j : Fin grating.n) : Ep.K.Rapid 0 0 (S.coeff j)
  weight : Ep.K.Rapid 0 0 S.weight
  coeff_near (j : Fin grating.n) (x : ℋ (X 3)) : Cv x 0 → Cv (S.coeff j x) (grating.coeff j)
  weight_near (x : ℋ (X 3)) : Cv x 0 → Cv (S.weight x) 1

end Central

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
