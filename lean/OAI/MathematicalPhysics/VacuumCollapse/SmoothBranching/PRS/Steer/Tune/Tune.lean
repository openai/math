module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Solve

/-!
# Steering both horizons: tunable rates

For IV Rd we need more than north-south. Obtain the explicit
angular polynomial response patterns of `Sphere.Steer.Pole` (thus
full control of wind jets and gravity values at two angular poles),
simultaneously in both chambers. As in `Steer.API` this is a *linear*
problem; actual nonlinear projections are separate.

Alongside `Eye.read` use a gravity reading (`heat`) in the same spirit,
at every angle. Their geometric meanings are exact first variations
(`TuneCalc`). They are linear in the perturbation under mild regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar Cyl Render Render.Gas Spec
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Half-time-time metric on a chamber ray. -/
def value (g : Fabric) (i : Bool) (x : V 3) (r : ℝ) : ℝ :=
  Eye.G g i (Eye.pt r x) 0 0 / 2

/-- Opposite time-radial metric on a chamber ray (at .1 this is `Eye.scale`). -/
def area (g : Fabric) (i : Bool) (x : V 3) (r : ℝ) : ℝ :=
  -(sp (Eye.G g i (Eye.pt r x) 0) ⬝ᵥ x)

/-- Candidate variation of `Sheet.grav` at the spherical horizon:
differentiate value'/area, including the sheet's radial displacement. -/
def heat (g h : Fabric) (i : Bool) (x : V 3) : ℝ :=
  let a := area g i x 0.1
  let κ := deriv (value g i x) 0.1 / a
  let D := Eye.displacement g h i x
  (deriv (value h i x) 0.1 + deriv (deriv (value g i x)) 0.1 * D -
    κ * (area h i x 0.1 + deriv (area g i x) 0.1 * D)) / a

/-- A reading on both faces. -/
abbrev Pattern := Bool → V 3 → ℝ × V 3

def answer (g h : Fabric) : Pattern :=
  fun i x => (heat g h i x, Eye.read g h i x)

/-- A linearized response in the real pair format of `Steer.API`.
No positivity requirement on stencil. -/
def Response (n : ℕ) (B : Box) (b : Launch) (P : Pattern) : Prop :=
  Stencil b ∧ ∃ (T : Fin 2 → Met) (h : Fin 2 → Motion),
    T 0 = beam B.g b ∧ WaveSolution n 0 (background B) T h ∧
    ∀ h' : Fabric, (∀ x ∈ X, ContDiffAt ℝ 3 h' x) →
      (∀ x ∈ X, met h' x = (h 0).g x) →
      ∀ i x, rad x = 1 → answer B.g h' i x = P i x

abbrev Marks := Bool → Sphere.Steer.Pole.Mark

def design (m : Marks) : Pattern :=
  fun i x => (Sphere.Steer.Pole.heat (m i) x, Sphere.Steer.Pole.wind (m i) x)

def iso (v : Bool → ℝ) : Pattern := fun i _ => (v i, 0)

/-- The stencil-response relation is linear. All polynomial designs
are reached; the constant stencil realizes a purely isotropic signal.
Adding a large constant to any selected stencil will give positivity,
with an isotropic cost. -/
structure Rank (n : ℕ) (B : Box) : Prop where
  add {b c p q} : Response n B b p → Response n B c q →
    Response n B (b + c) (p + q)
  smul {b p} : Response n B b p → ∀ r : ℝ, Response n B (r • b) (r • p)
  full (m : Marks) : ∃ b, Response n B b (design m)
  one : ∃ v, Response n B 1 (iso v)

/-- Joint steering; hypotheses as in `Steer.API`. -/
class API : Prop where
  steer {n} (hn : 100 ≤ n) {B : Box} {test} :
    Spec.Sound test → B.High (n + 200) → Damping.Gentle (n + 150) B.g →
    |B.p.b false - B.p.b true| < 0.001 →
    (∃ i, B.p.AxisPass test i ∧ ∀ k : ℕ, 2 * B.p.b i ≠ k) →
    Rank n B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Tune
