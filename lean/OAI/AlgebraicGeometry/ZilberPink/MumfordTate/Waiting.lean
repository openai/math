module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ComparisonData
import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagRetract

/-!
# Waiting
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid Filter

section
variable [M : World] [Arith M]

lemma dawn : ∀ᶠ k : ★ℝ in atTop, Huge k := by
  obtain ⟨x,h⟩ := exists_huge (M:=M)
  exact (eventually_ge_atTop x).mono fun _ le => h.of_le le

lemma late (x : ★ℝ) : ∀ᶠ k in atTop, Subpower k x := by
  obtain ⟨t,h⟩ := exists_huge (M:=M)
  have g := Availability.Gap.exp (h.of_le (le_max_left _ x))
  filter_upwards [eventually_ge_atTop (sExp (max t x))] with k le
  exact ((g.jump.trans (Poly.self.of_le le) g.upper.nonneg (g.upper.of_le le)).of_le (le_max_right ..))

lemma late_max {I J V : Type} [Finite I] [Finite J] [Field V] [Readout (★ℝ) V]
    (x : Matrix I J V) : ∀ᶠ k in atTop, MaxEntry (Subpower k) x :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ => late _

end

lemma cheap_late : ∀ᵂ M, ∀ {i : Ix} [Finite i.E] (S : WeightSummand i) [Finite S.deck.E],
    ∀ᶠ k in atTop, Cheap k S.posts := by
  eventually M =>
  intro i _ S _
  filter_upwards [late_max (S.posts.map zReal), late_max S.row] with k a b
  exact ⟨ComparisonGauge.unit.mpr a,S.row,‡posts_back S,ComparisonGauge.unit.mpr b⟩

lemma steady_late : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E] (R : ExpressionBounds X e)
    (S : WeightSummand (X.track e)) [Finite S.deck.E] (y : Head X),
    ∀ᶠ k in atTop, Steady R k S y := by
  eventually M =>
  intro _ _ X e _ R S _ y
  have a := R.fits y
  obtain ⟨r,s⟩ := split_comap (good_of_fits (a.preimage (‡posts_inj S))) (good_of_fits a) rfl
  filter_upwards [late_max r] with k h
  exact fun _ => ⟨_,r,s,h.relax .poly⟩

lemma tick_tock : ∀ᵂ M, Tendsto (radix (M:=M)) atTop atTop := by
  eventually M =>
  apply tendsto_atTop.mpr
  intro x
  apply eventually_atTop.mpr
  transfer
  exact eventually_atTop.mp (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)) x)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
