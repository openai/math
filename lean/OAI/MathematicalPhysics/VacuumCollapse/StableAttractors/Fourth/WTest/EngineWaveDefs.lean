module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weak oscillatory tests for EHits

In lieu of a general WF-set calculus, we work with pairings against
geometric optics waves on **microscopic, isotropic spacetime balls**.
This file contains the definitions. The threshold in `WKB` and radius in `spot` are tuned to the
gap between frequencies for positive loss and frequencies in
interference forcing.

The phase may be approximate to negligible error (eikonal defect); its
frequency needs a lower bound just at the center. All tests on this ball
are indexed by this **same** center; we won't have to move the center
or change the shape of a test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory
open Ep (K)

/-- Spacetime gradient, in cylinder coordinates. -/
def grad (f : X 4 → ℝ) (y : X 4) : X 4 := fun i => pd i f y

/-- The elementary wave, with amplitude `a`. No conjugation. -/
def wave (φ : X 4 → ℝ) (a : X 4 → ℂ) (y : X 4) : ℂ :=
  Complex.exp (Complex.I * φ y) * a y

/-- Integral negligible. -/
def Cancels (f : ℋ (X 4 → ℂ)) : Prop :=
  K.Negl (∫ y, f y)

variable [Epoch]

/-- Cap for test wave amplitudes; also reciprocal width exponent for the test ball. -/
def rate : ℝ := 1.052 * Ep.a

def radius : ℋ ℝ := K.val ^ (-rate)

variable (x : ℋ (X 4))

/-- Domain of testing. -/
def spot : View K (X 4) :=
  View.of K (Metric.closedBall x radius)

theorem ampRate_pos : 0 < rate := mul_pos (by norm_num) Ep.a_pos

theorem spotRadius_pos [Cur] : 0 < radius := Real.rpow_pos_of_pos K.pos _

theorem spot_self : (spot x).has x :=
  Ev.all (Metric.mem_closedBall_self spotRadius_pos.le)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth to every fixed order on the closed ball. -/
def Smooth (f : ℋ (X 4 → F)) : Prop :=
  ∀ y : ℋ (X 4), (spot x).has y → UCAt ⊤ f y

/-- Compactly supported in the open ball. -/
def Tight (f : ℋ (X 4 → F)) : Prop :=
  Ev (tsupport f ⊆ Metric.ball x radius)

/-- Polynomially capped on the spot. -/
def Tame (f : ℋ (X 4 → F)) : Prop :=
  ∃ b, (spot x).Cap b f

/-- Amplitude class on this ball; no support condition. -/
def Amp (f : ℋ (X 4 → F)) : Prop :=
  (spot x).Cap rate f

end

/-- Basic phase class for oscillatory tests, ensuring stability
under differentiation. -/
structure Tone (φ : ℋ (X 4 → ℝ)) : Prop where
  smooth : Smooth x φ
  amp : Amp x (grad φ)

/-- A geometric-optics test phase on the spot at `x`.
Here `g` is the **covariant** metric. The phase is real. -/
structure WKB (g : ℋ (X 4 → Mat 4)) (φ : ℋ (X 4 → ℝ)) : Prop where
  smooth : Smooth x φ
  modt : K.Modt (grad φ x)
  lo : K.Lo (1.0555 * Ep.a) (grad φ x)
  bound : ∀ y : ℋ (X 4), (spot x).has y →
    K.g.Sym ⊤ (grad φ) y (fun _ => K.val ^ (0.1 * Ep.a)) ‖grad φ x‖
  eikonal : (spot x).Null (fun y => (g y).inv.bil (grad φ y) (grad φ y))

/-- Negative oscillatory test. Pairings against compact test waves on
this spot with this phase are negligible. The phase has to be in our basic
class to actually test anything; in use this will follow from the stronger
`WKB` condition. -/
structure Quiet (φ : ℋ (X 4 → ℝ)) (f : ℋ (X 4 → ℂ)) : Prop where
  smooth : Smooth x f
  pair : Tone x φ → ∀ a : ℋ (X 4 → ℂ), Amp x a → Tight x a →
    Cancels (fun y => f y * wave φ a y)

/-- Weak span of waves with phases satisfying `P`. To test against the
field it suffices to test against such waves. No coherence required in the
choice of wave between different centers or different testing functions.

Note in the `pair` step the amplitude `a` does **not** have to have compact
support. Only `t`, the test it is paired against, does.
-/
structure Span (P : (ℋ (X 4 → ℝ)) → Prop) (f : ℋ (X 4 → ℂ)) : Prop where
  smooth : Smooth x f
  pair : ∀ t : ℋ (X 4 → ℂ), Tame x t → Tight x t →
    (∀ φ : ℋ (X 4 → ℝ), P φ → Tone x φ →
      ∀ a : ℋ (X 4 → ℂ), Amp x a → Cancels (fun y => t y * wave φ a y)) →
    Cancels (fun y => t y * f y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest
