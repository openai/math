module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleHierarchy
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay

/-! Phase normalized to a sector. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Availability PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open HodgeMetric

lemma Phase.exists_turn : ∀ᵂ M, ∀ (S : Scale) β (n : ★ℤ), ∃ x : S.Phase β, x.turn = n := by
  eventually M =>
  intro S β n
  obtain ⟨s,hs⟩ : ∃ s, cnorm s = S.rs β := by
    transfer
    exact ⟨_, Complex.norm_of_nonneg (Real.exp_pos _).le⟩
  let τ := ☆(logRay (⬡(S.C * S.k)) + (n : ℂ))
  have hq : cnorm ☆(Puiseux.q τ) = S.rw := by
    transfer +zeta
    rw [Puiseux.q_add, Tangent.q_int, mul_one,norm_q_logRay]
  refine ⟨⟨s,τ,hs,hq⟩,?_⟩
  change ☆(⌊τ.re⌋) = n
  transfer +zeta
  simp [logRay_re]

lemma Visitor.exists_turn : ∀ᵂ M, ∀ {S : Scale} (p : S.Pick) {β}, β ∈ Set.Icc S.b₀ S.b₁ →
    ∀ n, ∃ v : S.Visitor, v.p = p ∧ v.β = β ∧ v.phase.turn = n := by
  eventually M =>
  intro S p β h n
  obtain ⟨x,e⟩ := ‡Phase.exists_turn S β n
  exact ⟨⟨p,β,h,x⟩,rfl,rfl,e⟩

structure Phase.Normal [M : World] [Arith M] {S : Scale} {β} (x : S.Phase β) : Prop where
  real : ☆((⬡(x.sector)).re ∈ Set.Icc 0 1)
  q : ☆(Puiseux.q (⬡(x.sector))) = x.w
  eq : ☆(⬡(x.sector) + (⬡(x.turn) : ℂ)) = x.τ
  cost : Holds (Cost S.k 1) x.sector

private lemma sector_bound {z : ℂ} {t : ℝ} (h : z.re ∈ Set.Icc 0 1) (k : 0 ≤ t)
    (q : ‖Puiseux.q z‖ = Real.exp (-t)) : ‖z‖ ≤ 1 + t := by
  rw [Puiseux.norm_q,Real.exp_eq_exp, neg_mul,neg_mul,neg_inj] at q
  have g : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have a : 0 ≤ z.im := nonneg_of_mul_nonneg_right (q.symm ▸ k) (by positivity)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_nonneg h.1, abs_of_nonneg a, ← q]
  exact add_le_add h.2 (le_mul_of_one_le_left a g)

lemma Phase.normal : ∀ᵂ M, ∀ {S : Scale}, S.Good → ∀ {β} (x : S.Phase β), x.Normal := by
  eventually M =>
  intro S h β x
  have e : ☆(⬡(x.sector) + (⬡(x.turn) : ℂ)) = x.τ := by
    transfer
    simp
  have q : ☆(Puiseux.q (⬡(x.sector))) = x.w := by
    generalize x.sector = z at *
    transfer [e]
    rw [← e,Puiseux.q_add, Tangent.q_int,mul_one]
  have r : ☆((⬡(x.sector)).re ∈ Set.Icc 0 1) := by
    transfer
    rw [Complex.sub_re, Complex.intCast_re]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨r,q,e,?_⟩
  change Cost _ _ (cnorm _)
  apply (((Cost.one h.k).mono zero_le_one).add h.Ck_cost h.k).of_le
  transfer [r,q,h.Ck.nonneg,x.radius_q]
  exact sector_bound r ‹_› (by rwa [q])

end OAI.AlgebraicGeometry.ZilberPink.Transport.Scale
