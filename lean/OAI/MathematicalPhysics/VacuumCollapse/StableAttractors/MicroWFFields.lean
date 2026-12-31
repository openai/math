module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFBasic

/-!
# Field hypotheses for wavefront tests in powers

Three typical regularity hypotheses:

* `JetMod` at a point;
* `HitTame` on the spatial resolutions of a test at a point;
* `FieldOK` on the whole space.

Regularity is needed only for each fixed order separately. We also
do not require an a priori frequency cap: moderate bounds for each
derivative suffice for most qualitative microlocal tests.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

variable {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]

namespace Axes

/-- Axis-aligned scaling around center `c`, expressed in coordinates. -/
def zoom (N : ι → ℝ) (c y : E) : ι → ℝ :=
  fun i => N i * coord i (y-c)

/-- Volume scale of a phase-space test aperture, for nonzero resolutions. -/
def vol (N : ι → ℝ) : ℝ := (∏ i, |N i|)⁻¹

variable {V : Type} [MeasureSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Wavefront test integral. -/
def test (χ : E → ℂ) (u : E → V) (ξ : E) : V := ft (fun y => χ y • u y) ξ

end Axes

namespace Scale

variable (K : Scale)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Moderate jet: regularity and moderate derivatives through each fixed order. -/
structure JetMod (u : ℋ (E → V)) (x : ℋ E) : Prop where
  uc : UCAt ⊤ u x
  modt (w : List ι) : K.Modt (pds w u x)

/-- Moderate jets within the spatial resolution. -/
def HitTame (N : ℋ (ι → ℝ)) (u : ℋ (E → V)) (x : ℋ E) : Prop :=
  ∀ y : ℋ E, K.XNear N x y → K.JetMod u y

/-- Moderate jets globally. -/
def FieldOK (u : ℋ (E → V)) : Prop :=
  ∀ x : ℋ E, K.JetMod u x

/-- Support of moderate diameter (empty is fine). -/
def SuppMod (u : ℋ (E → V)) : Prop :=
  ∀ x y : ℋ E, Ev (u x ≠ 0) → Ev (u y ≠ 0) → K.Modt (x - y)

end

variable {V : Type} [MeasureSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Upper exponent on the unnormalized test integral. -/
def HitBd (N : ℋ (ι → ℝ)) (u : ℋ (E → V)) (x ξ : ℋ E) (b : ℝ) : Prop :=
  ∀ χ : ℋ (E → ℂ), K.Aperture N x χ → K.Bd b (Axes.test χ u ξ)

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
