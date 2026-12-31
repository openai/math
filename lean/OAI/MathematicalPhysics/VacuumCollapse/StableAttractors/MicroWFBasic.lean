module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroVolume
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Wavefront tests in powers (Conv.2)

`K.Hit N u x ξ` asks whether a phase-space window sees a non-negligible
Fourier coefficient. Position tolerance in coordinate `i` is `1 / N i`
and frequency tolerance is `N i`, up to subpowers. The function lives
directly in physical space with complex (possibly vector) values.
No periodicity or global regularity is built in: the test is local on
the indicated position tolerances.

The tolerances use actual subpowers, not small fixed powers. Thus one
can subsequently change tolerances by small powers, and charge
compositions of tolerances precisely. Detailed quantitative costs in
an argument can use `K.HitLo` (unnormalized integral).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory

variable (K : Scale) {E ι V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι] [MeasureSpace E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

namespace Scale

/-- Admissible window frequency tolerances: positive, polynomial upper
and lower bounds. -/
structure Res (N : ℋ (ι → ℝ)) : Prop where
  pos (i : ι) : Ev (0 < N i)
  mod (i : ι) : K.Modt (N i)
  inv (i : ι) : K.Modt ((N i)⁻¹)

/-- Near at window *frequency* tolerances. -/
def FNear (N : ℋ (ι → ℝ)) (ξ η : ℋ E) : Prop :=
  ∀ i, K.g.Dom (Axes.coord i (ξ - η)) (N i)

/-- Near at window *position* tolerances. -/
def XNear (N : ℋ (ι → ℝ)) (x y : ℋ E) : Prop :=
  K.FNear (fun i => (N i)⁻¹) x y

/-- Test aperture: derivative costs within resolution; support near the center. -/
structure Aperture (N : ℋ (ι → ℝ)) (x : ℋ E) (χ : ℋ (E → ℂ)) : Prop where
  sym (y : ℋ E) : K.g.Sym ⊤ χ y N 1
  near {y : ℋ E} : Ev (χ y ≠ 0) → K.XNear N y x

end Scale

namespace Axes

/-- Forward Fourier integral in coordinates. No prefactor; phase `- dot ξ y`. -/
def ft (u : E → V) (ξ : E) : V :=
  ∫ y, wave (-ξ) y • u y

end Axes

namespace Scale

/-- Detection by a windowed Fourier coefficient with lower exponent at least `b`.
No volume normalization. -/
def HitLo (N : ℋ (ι → ℝ)) (u : ℋ (E → V)) (x ξ : ℋ E) (b : ℝ) : Prop :=
  ∃ χ : ℋ (E → ℂ), K.Aperture N x χ ∧ K.Lo b (Axes.ft (fun y => χ y • u y) ξ)

/-- Detection by a non-negligible windowed Fourier coefficient. -/
def Hit (N : ℋ (ι → ℝ)) (u : ℋ (E → V)) (x ξ : ℋ E) : Prop :=
  ∃ b, K.HitLo N u x ξ b

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
