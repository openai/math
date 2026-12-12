module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcCertification
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleHierarchy

/-! Choosing depth for a picked neighborhood service. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]
section
variable [M : World] [Arith M] {n : Ix} (X : EstimateFamily n) (S : Scale)

abbrev price : ★ℝ := ☆((X.K : ℝ))

structure DepthBound (y : X.Mark) (u : ★ℝ) : Prop where
  ready : ☆(X.Ready y u)
  breeze : S.breeze ≤ sExp u
  soft : S.Soft (sExp (X.price*u))
  le : X.price*u ≤ S.k

lemma DepthBound.wet {X : EstimateFamily n} {S} {y u} (r : X.DepthBound S y u)
    {z} (h : InSmallDisc S.Soft z) : cnorm z < sExp (-(X.price*u)) := by
  rw [RealAPI.exp_neg,← one_div,lt_div_iff₀ (RealAPI.exp_pos _) ]
  exact h (RealAPI.exp_pos _).le r.soft

end

open RealAPI

lemma Cert.pitch : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ p, ∃ u, X.DepthBound S (X.landing (j p)) u := by
  eventually M =>
  intro _ _ n _ X S d x j c h p
  let f := ☆(X.floor (⬡(j p)).y)
  let u := sLog (max f S.breeze)
  have b := h.dust_gap.upper
  have hu : 1 ≤ u := b.log.one_le.trans (log_le_log b.pos (le_max_right ..))
  have e : sExp u = max f S.breeze := exp_log (b.pos.trans_le (le_max_right ..))
  obtain ⟨-,m,g,soft⟩ := c.admits p
  have t : S.Soft (sExp u) := e.symm ▸ soft.max Poly.self
  have k := c.good
  have r : S.Soft (sExp (X.price*u)) := by
    apply (t.pow (exp_pos _).le d b).of_le
    transfer [k,hu]
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by simpa using Nat.cast_le (α := ℝ) |>.mpr k.K_le)
      (zero_le_one.trans hu))
  refine ⟨u,?_,e.symm ▸ le_max_right ..,r,?_⟩
  · have s : ☆(X.floor (⬡(j p)).y) ≤ sExp u := e.symm ▸ le_max_left ..
    transfer [m,g,hu,s]
    exact ⟨m,g,hu,s⟩
  · have a := Gap.rpow_end h.k h.γ h.γ_pos h.γ_lt
    exact exp_le_exp.mp ((a.lift (exp_pos _).le r).lt a.upper).le

lemma ArcInput.slope : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S j a W}, X.ArcInput S j a W → S.Good →
    ∀ p, ☆‖⬡(X.direction S p a)‖ ≤ S.breeze := by
  eventually M =>
  intro _ _ n _ X S j a W w h p
  have b (i) := h.bound (w.pin i) p
  transfer [b]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr b

section
variable [M : World] [Arith M] {n : Ix} (X : EstimateFamily n)

abbrev dance (y : X.Mark) (a : X.Slope) (u : ★ℝ) (z : ★ℂ) : Prop :=
  ☆(X.ArcBounds y a u z)

end

variable [Rules]

lemma dancing : ∀ᵂ M, ∀ {n : Ix} {X : EstimateFamily n} {S} {y : X.Mark} {u} {d : ★ℕ}
    {a : X.Slope}, ☆(X.Good d) → X.DepthBound S y u → ☆‖a‖ ≤ S.breeze →
    ∀ ⦃z⦄, InSmallDisc S.Soft z → X.dance y a u z := by
  eventually M =>
  intro n X S y u d a k r b z h
  transfer [k,r.ready,b.trans r.breeze,r.wet h]
  exact k.dance ‹_› ‹_› ‹_›

end OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
