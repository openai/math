module

meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims

/-!
# Hypotheses for the template and deep solves

EBad.2–3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Set I Wedge ER HFMax
open Ep (K)

variable [Epoch]

/-- The local wave on a test metric. -/
def wave [Cur] (j : Job) (g : TenF) := j.shape.wave Region.interior.frozen g

/-- Deep HF feedback uses order `j.order+20` (cf. EBad.2). The *thin*
bootstrap on source pieces deeper than the transition depth uses this
(possibly lower) order. -/
@[price_unfold] def thinLevel (j : Job) := max 120 (j.order - 500)

/-- Near the axis, below (or at) the lower barrier or extremely deep. These points are
already good for the error in using a template. -/
def quietZone [Cur] (φ : X 4 → X 4) (r : ℝ) : Set (X 4) :=
  let D := Ep.play φ 50
  φ '' {x ∈ D.wedge | ‖D.rel x‖ ≤ r ∧
    (D.v x ≤ D.lo (D.θ x) ∨ D.ρ x ≤ K.val ^ (-1.8 * Ep.p))}

/-- Through root−300, this (tiny) power loss suffices. -/
@[price_unfold] def scar : ℝ := Ep.a * Epoch.big 47_069_000

/-- Hypotheses on actual and comparison coefficients, used in the first two
phases of EBad. Coefficient tests use wedge level 50. -/
structure DeepInputs (φ : ℋ (X 4 → X 4)) (A : ℝ) : Prop where
  lab : Ev (∃ z, Ep.Nearby z ∧ φ = Source.chart z)
  domains : Ev (∀ w ∈ Icc (20:ℝ) 58,
    let D := Ep.play φ w
    Ep.wedge w = φ '' D.wedge ∧ Ep.Wpunct w = φ '' (D.wedge ∩ D.punct))

  guards : Ev (
    let D := Ep.play φ 50
    D.Guards (pullMetric φ (tensor Ep.template)) D.wedge ∧
    D.Guards (pullMetric φ (tensor Ep.gStar)) D.wedge)
  temporal : Ev (∀ p ∈ Ep.wedge 50,
    Temporal (tensor Ep.template p) ∧ Temporal (tensor Ep.gStar p))

  smooth (j : Job) : Ev (COn ⊤ (wave j Ep.gStar) (Ep.wedge 50))
  actual (j : Job) :
    (Ep.wedgeV 50).Band (Ep.root - 300) (100 * Ep.p) scar (wave j Ep.gStar)
  template (j : Job) :
    (Ep.wedgeV 50).Band (Ep.root + 25) (100 * Ep.p) 0 (wave j Ep.template)
  agree : ∃ r : ℋ ℝ, Ev (0 < r) ∧ K.Lo 0 r ∧ ∀ j : Job,
    (View.of K (quietZone φ r)).Null (wave j Ep.template - wave j Ep.gStar)

  feedback (j : Job) (γ : ℋ ℝ) (_ : j.Rate γ A) :
    ∀ k ≥ j.order + 20, HFMax.Stable (Ep.wedge 50) (wave j Ep.template) k γ
  thin (j : Job) (γ : ℋ ℝ) (_ : j.Rate γ A) :
    ∀ k ≥ thinLevel j, HFMax.Stable (Ep.wedge 50) (wave j Ep.template) k (γ + 1000 * Ep.κ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
