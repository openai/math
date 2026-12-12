module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcComparison
public import OAI.AlgebraicGeometry.ZilberPink.Availability.PhaseBounds
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-! From a receipt to a glossy sample. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

open Transport.Scale

abbrev tone [M : World] {n : Ix} (X : EstimateFamily n) : ★ℤ := ☆X.V.w

lemma Cert.gloss : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a v N}, X.PhaseEstimate S j a v N → S.PolarizedFrame N X.tone (X.gauge S j v.p) := by
  eventually M =>
  intro _ _ n _ X S d x j c h a v N r
  have := h.giant
  have price := ‡Cert.price c
  constructor
  · transfer [r]; exact r.anti
  · apply ‡(asGL_bound ℂ) readsComplex price
    transfer [r]; exact r.polar
  · obtain ⟨g,b,t⟩ : ∃ g : iGL ℂ n.E, carriesFrame N g ∧
        ☆(both ((GeneralLinearGroup.map (algebraMap ℝ ℂ)
          (X.gaugeAt (⬡(j v.p)).y (⬡(S.C*S.k))))⁻¹ * g)) ≤ X.price := by
      transfer [r]; exact r.frame
    refine ⟨g,b,?_⟩
    unfold GaugeClose cxGL cxMap gauge
    lin_simp
    apply ‡(asGL_bound ℂ) readsComplex (price.subpower h.k)
    transfer [t]
    exact t

variable [Rules]

lemma Cert.blur : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ {a W}, X.ArcInput S j a W → ∀ {v N}, X.PhaseEstimate S j a v N →
      ∀ l t, NearFlags S.Error (S.focusHead (X.snap S j) W.F v l t) (sailFlag N) := by
  eventually M =>
  intro _ _ n _ X S d x j c h a W w v N r l t
  have := h.starboard_giant
  have u := h.stern_gap.upper
  obtain ⟨g,b,e⟩ : ∃ g : iGL ℂ n.E, ☆‖g.val - 1‖ ≤ sExp (-(S.C*S.k)/2) ∧
      ☆(N.F = push g.val (push ((X.shot (⬡(j v.p))).spin (⬡(v.phase.sector))).val
        (X.hodge (⬡(X.visit (X.landing (j v.p)) (X.direction S v.p a) v.phase.s))))) := by
    transfer [r]; exact r.blur
  refine ⟨asGL ℂ n.E g, ?_,?_⟩
  · have drop : BoundLE S.Error (Mist (Subpower S.starboard)) :=
      BoundLE.drop u (by norm_num)
    apply Pert.of_mist _ drop
    lin_simp
    apply ‡(asMat_bound ℂ) readsComplex
      ((cost_rpow_rat u (-1/2)).mono (by norm_num))
    transfer [b]
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp, ← Rat.cast_def]
    convert b using 2
    push_cast; ring
  · rw [focusHead,(‡Cert.reads c h w v.p).view,(‡shotEq X S j v.p).spin]
    funext i
    unfold flag sailFlag
    lin_transfer [e]
    exact fun q => congrFun q.symm _

end OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
