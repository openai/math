module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleComparison
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleBounds
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.LoopRing

/-! Scale tiers and puddles. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open RealAPI

section
variable [M : World] [Arith M]

/-- Duplicate the swell formula (separate imports). -/
abbrev puff (S : Scale) (β : ★ℝ) := sExp (S.k ^ β)

variable {S : Scale}

namespace Good
variable (h : S.Good)
include h

lemma dust_gap : Gap S.k S.breeze := Gap.exp_rpow h.k h.γ h.γ_pos

lemma end_gap {x} (b : Limited x) (p : 0 < st x) (q : st x < 1) :
    Gap (S.puff x) S.starboard :=
  Gap.exp_of_tiny (h.k.rpow_of_st p) h.Ck <| by
    have a : Tiny (S.k ^ x / S.k) := by
      nth_rw 2 [← rpow_one S.k]
      rw [← rpow_sub h.k.pos]
      exact ((b.sub Limited.one).cost_rpow h.k).tiny (by
        simpa [b.st_sub Limited.one] using q) (rpow_nonneg h.k.nonneg _) h.k
    exact a.of_le (div_nonneg (rpow_nonneg h.k.nonneg _) h.Ck.nonneg)
      (div_le_div_of_nonneg_left (rpow_nonneg h.k.nonneg _) h.k.pos h.le_Ck)

lemma stern_gap : Gap S.breeze S.starboard := h.end_gap h.γ h.γ_pos h.γ_lt

lemma soft : BoundLE (Poly S.k) S.Soft := h.dust_gap.poly

lemma deep : SmallDisc.Deep S.Soft :=
  ⟨_, inv_pos.mpr h.stern_gap.upper.pos,h.stern_gap.inv⟩

lemma wetRadius : ∃ r : ★ℝ, 0 < r ∧ ∀ z, cnorm z < r → InSmallDisc S.Soft z := by
  obtain ⟨r,a,b⟩ := h.deep
  exact ⟨r,a,fun _ q => b.mono q.le⟩

lemma giant : Giant S.k := ⟨h.k⟩
lemma breeze_giant : Giant S.breeze := ⟨h.dust_gap.upper⟩
lemma starboard_giant : Giant S.starboard := ⟨h.stern_gap.upper⟩

lemma error : BoundLE S.Error (Mist S.Soft) := h.stern_gap.drop (by norm_num)

lemma salt [AutWorld M] (p) (x : S.K) : Holds S.Soft (S.twist p x) :=
  h.dust_gap.upper.cost.poly.of_le (h.bound x.2 p)

variable {β} (w : β ∈ Set.Icc S.b₀ S.b₁)
include w

lemma puff_gap : Gap S.breeze (S.puff β) :=
  Gap.rpow_pair h.k h.γ (h.beta w) h.γ_pos (h.γ_beta w)

lemma puff_end : Gap (S.puff β) S.starboard :=
  h.end_gap (h.beta w) (h.beta_pos w) (h.beta_lt w)

lemma wet (x : S.Phase β) : InSmallDisc S.Soft x.s := by
  change Mist _ (cnorm _)
  rw [x.radius,rs,RealAPI.exp_neg]
  exact (h.puff_gap w).inv

end Good

lemma Visitor.wet (v : S.Visitor) (h : S.Good) : InSmallDisc S.Soft v.phase.s := h.wet v.window _

lemma Phase.nonzero {β} (x : S.Phase β) : x.s ≠ 0 := by
  intro e
  have a := x.radius
  rw [e,ComplexAPI.cnorm_zero] at a
  exact (exp_pos _).ne a

end

lemma Good.pool : ∀ᵂ M, ∀ [AutWorld M] {S : Scale}, S.Good → ∀ p, Nonempty (S.Pool p) := by
  eventually M =>
  intro _ S h p
  have := h.breeze_giant
  exact ‡SmallDisc.build h.deep _ (h.salt p)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
