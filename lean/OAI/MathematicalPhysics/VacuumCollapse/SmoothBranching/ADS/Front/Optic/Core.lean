module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Rate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard

/-!
# Rays and transported observables for the early passage

In the spirit of ADS. We organize the
leading oscillatory propagation by transporting *phase-space tests*.
Indeed the method of moments along Hamiltonian flow will use only a few
spatial pseudodifferential observables and an ordinary energy argument
on each tested wave. This avoids caustic phase choices. The same
geometry, viewed forward from launch labels, enters the incidences.

This file fixes the definitions; see other files for estimates.

## Conventions

* We always use the positive flow, increasing **Past** time;
  for the negative sheet one reverses spatial momentum.
* The Bool `a` indexes the launch pole (false = north).
  Launch direction `n : V 3` has Euclidean norm `rad n = 1`,
  a covector in the right-invariant frame at that pole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Years
open scoped ContDiff

def pole (a : Bool) : S3 := if a then -1 else 1

section

variable [Request] [Design] [Moment]

/-- Flat offset surface; used only for short launch times and unit directions. -/
def sheet (a : Bool) (n : V 3) (t : ℝ) : S3 :=
  S3.exp ((t - A) • n) * pole a

def start (a : Bool) (n : V 3) : S3 :=
  sheet a n 0

end

section
variable [Request] [Design] [Scene] [WGeo.Yard] [UIdx]

/-- Exact rays in the circle metric, with line times and a spherical
Lagrangian offset prescribed on the slice at zero.
These need not be vertex rays of the perturbed metric.
The offset affects the observations already to first order,
but allows a second-order match for launching.
-/
def off (a : Bool) (n : V 3) (t : ℝ) : WGeo.Ray.Point :=
  WGeo.Ray.flow WGeo.Yard.dome .pos 0 t (start a n, n)

/-- Central (marked) rays, from the actual pole. -/
def mark (a : Bool) (n : V 3) (t : ℝ) : WGeo.Ray.Point :=
  WGeo.Ray.flow WGeo.Yard.dome .pos 0 t (pole a, n)

/-- Phase at launch section, transported from arbitrary phase. -/
def seed (t : ℝ) (x : S3) (p : V 3) : WGeo.Ray.Point :=
  WGeo.Ray.flow WGeo.Yard.dome .pos t 0 (x, p)

def aim (t : ℝ) (x : S3) (p : V 3) : V 3 := dir (seed t x p).2

def energy (t : ℝ) (x : S3) (p : V 3) : ℝ := rad (seed t x p).2

/-- The vanishing coordinate. Its quantization will essentially detect
distance to the offset Lagrangian. -/
def z (a : Bool) (t : ℝ) (x : S3) (p : V 3) : V 4 :=
  (seed t x p).1.1 - (start a (aim t x p)).1

/-- Seed separation from pole. Used to define the tube. -/
def radius (a : Bool) (t : ℝ) (x : S3) (p : V 3) : ℝ :=
  rad ((seed t x p).1.1 - (pole a).1)

def inTube (a : Bool) (t : ℝ) (x : S3) (p : V 3) : Prop :=
  p ≠ 0 ∧ radius a t x p ≤ 10 * rho

open Classical in
/-- Tube cutoff (with ample room), taken to be zero at zero momentum. -/
def iris (a : Bool) (t : ℝ) (x : S3) (p : V 3) : ℝ :=
  if p = 0 then 0 else Ramp.step (2 - (radius a t x p / rho) ^ 2)

/-- Tube and frequency localization. -/
def base (hard a : Bool) (t : ℝ) (x : S3) (p : V 3) : ℝ :=
  iris a t x p * band hard (energy t x p)

/-- Transported angular test with cutoff.
For `f = 1` this will serve as a transported identity. -/
def J (hard : Bool) (f : Bool → V 3 → ℝ) (t : ℝ) (x : S3) (p : V 3) : ℝ :=
  ∑ a : Bool, base hard a t x p * f a (aim t x p)

/-- Energy-weighted version. -/
def Y (hard : Bool) (f : Bool → V 3 → ℝ) (t : ℝ) (x : S3) (p : V 3) : ℝ :=
  J hard f t x p * Real.sqrt (m * energy t x p)

/-- Vanishing observable with frequency factor.
One will control its action without paying that factor. -/
def Z (hard a : Bool) (i : Fin 4) (t : ℝ) (x : S3) (p : V 3) : ℝ :=
  base hard a t x p * z a t x p i * energy t x p

end

section

variable [Request] [Design] [Scene]

/-- Admissible angular test at a derivative loss exponent. Extra
size, sign or area conditions may be used separately. -/
structure Spice (r : ℝ) (f : Hy (Bool → V 3 → ℝ)) : Prop where
  smooth : Ev (∀ a, ContDiff ℝ ∞ (f a))
  jet (k : ℕ) :
    Ev (∀ a x, ‖iteratedFDeriv ℝ k (f a) x‖ ≤ N ^ (r * ((k : ℝ) + 1)))

end

section

variable [Request] [Design] [Scene] [WGeo.Yard] [UIdx]

theorem energy_nonneg (t : ℝ) (x : S3) (p : V 3) : 0 ≤ energy t x p := rad_nonneg _

theorem radius_nonneg (a : Bool) (t : ℝ) (x : S3) (p : V 3) :
    0 ≤ radius a t x p := rad_nonneg _

theorem iris_nonneg (a : Bool) (t : ℝ) (x : S3) (p : V 3) :
    0 ≤ iris a t x p := by
  unfold iris
  split
  · exact le_rfl
  · exact Ramp.step_nonneg _

theorem iris_le_one (a : Bool) (t : ℝ) (x : S3) (p : V 3) :
    iris a t x p ≤ 1 := by
  unfold iris
  split
  · exact zero_le_one
  · exact Ramp.step_le_one _

variable {a : Bool} {t : ℝ} {x : S3} {p : V 3}

theorem iris_one (hp : p ≠ 0) (h : radius a t x p ≤ rho) :
    iris a t x p = 1 := by
  have hd := (div_le_one rho_pos).mpr h
  rw [iris, ite_eq_right hp]
  apply Ramp.step_one
  exact le_sub_comm.mpr ((pow_le_one₀
    (div_nonneg (radius_nonneg ..) rho_pos.le) hd).trans (by norm_num))

theorem iris_support (h : iris a t x p ≠ 0) :
    p ≠ 0 ∧ radius a t x p < 2 * rho := by
  have hp : p ≠ 0 := fun hp => h (ite_eq_left hp)
  rw [iris, ite_eq_right hp] at h
  refine ⟨hp, ?_⟩
  by_contra! h'
  exact h (Ramp.step_zero (sub_nonpos.mpr ((show (2:ℝ) ≤ 2^2 by norm_num).trans
    (pow_le_pow_left₀ zero_le_two ((le_div_iff₀ rho_pos).mpr h') _))))

theorem iris_tube (h : iris a t x p ≠ 0) : inTube a t x p :=
  ⟨(iris_support h).1, (iris_support h).2.le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) rho_pos.le)⟩

theorem base_tube {hard : Bool} (h : base hard a t x p ≠ 0) : inTube a t x p :=
  iris_tube (left_ne_zero_of_mul h)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
