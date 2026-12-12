module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.SampleDepth
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalFiltration
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm

/-! Snapshot projections, casts and soft comparison periods. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

local instance {n : Type} [DecidableEq n] [Fintype n] : Nonempty (MHS n) :=
  ⟨MHS.step _ 0⟩

section
variable [M : World] [Arith M] {n : Ix} [Finite n.E] (X : EstimateFamily n)

abbrev fiber (y : X.Mark) : ★(MHS n.α) := ☆(X.c.fiber y)
abbrev fork (y : X.Mark) := asGL ℂ n.E ✧((⬡(X.fiber y)).mu twoU)
abbrev P (y : X.Mark) := asGL ℂ n.E ✧(X.c.P y)

variable [AutWorld M] [TwoAdic M]

structure ComparisonEq (S : Scale) (j : S.Pick → X.Step) (p : S.Pick) : Prop where
  P : (X.snap S j).P p = X.P (X.landing (j p))
  H : (X.snap S j).H p = X.fork (X.landing (j p))
  spin τ : (X.snap S j).spin p τ = asGL ℂ n.E ✧((X.shot (⬡(j p))).spin τ)
  move m : (X.snap S j).move p m = asGL ℚ_[2] n.E ✧((X.shot (⬡(j p))).move m)

end

lemma shotEq : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    (X : EstimateFamily n) (S) (j) (p), X.ComparisonEq S j p := by
  eventually M =>
  intro _ _ n _ X S j p
  constructor
  · apply congrArg (asGL ℂ _)
    transfer; rfl
  · apply congrArg (asGL ℂ _)
    transfer; rfl
  · intro τ; apply congrArg (asGL ℂ _)
    transfer; rfl
  · intro m; apply congrArg (asGL ℚ_[2] _)
    transfer; rfl

variable [Rules]

lemma Cert.casts : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j →
    ∀ p, Casts ((X.snap S j).H p) d ∧
      quiescent ((X.snap S j).H p) = X.flag (X.landing (j p)) := by
  eventually M =>
  intro _ _ n _ X S d x j c p
  rw [(‡shotEq X S j p).H]
  have k := c.good
  obtain ⟨a,b⟩ := ‡casts_mhs n.E (X.fiber (X.landing (j p))) d (by
    transfer [k]
    exact (X.c.fiber_fits k.periodVariation _).mono k.L_le)
  refine ⟨a,b.trans ?_⟩
  apply congrArg (asFlt ℂ _)
  transfer
  rfl

lemma visit_zero : ∀ᵂ M, ∀ {n : Ix} (X : EstimateFamily n) y a, X.visit y a 0 = y := by
  eventually M =>
  intro n X y a
  transfer
  exact X.walk_zero y a

omit [Rules] in
lemma P_dance : ∀ᵂ M, ∀ {n : Ix} [Finite n.E] {X : EstimateFamily n} {S : Scale} {y a u z},
    S.Good → X.DepthBound S y u → X.dance y a u z →
    Both S.Soft (X.P (X.visit y a z)) := by
  eventually M =>
  intro n _ X S y a u z h r d
  have := h.breeze_giant
  apply ‡(asGL_bound ℂ) readsComplex r.soft
  transfer [d]
  exact d.cost

lemma Cert.P : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ p, Both S.Soft ((X.snap S j).P p) := by
  eventually M =>
  intro _ _ n _ X S d x j c h p
  obtain ⟨u,r⟩ := ‡Cert.pitch c h p
  let a : X.Slope := ✧0
  rw [(‡shotEq X S j p).P, ← ‡visit_zero X (X.landing (j p)) a]
  apply ‡P_dance h r
  exact ‡dancing c.good r (by transfer +zeta; rw [norm_zero]; positivity) (wet_zero _)

end OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
