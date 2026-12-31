module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Uniform lower bounds on degrees at step slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {R : Arith} {X : R.Bundle} {r w : ℝ} {P : Profile G → X.Cut}

namespace IsSlots

variable (h : IsSlots X r w P)
include h

private theorem rank_eq (f) : rk (P f) = r * min w f.mass := h.slot_rank f

theorem rdist_le_mul (f g) : rdist (P f) (P g) ≤ r * dist f g := by
  have le : P (f ⊓ g) ≤ P f ⊓ P g := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  rw [rdist_eq, ← h.slot_sup]
  refine (sub_le_sub_left (rk_mono le) _).trans ?_
  rw [h.rank_eq, h.rank_eq, ← mul_sub, Profile.dist_eq_mass_sup_sub_inf]
  apply mul_le_mul_of_nonneg_left _ h.mult_nonneg
  rcases le_total (f ⊓ g).mass w with h₁|h₁
  · rw [min_eq_right h₁]
    exact sub_le_sub (min_le_right ..) le_rfl
  · rw [min_eq_left h₁]
    exact (sub_nonpos.mpr (min_le_left ..)).trans
      (by rw [← Profile.dist_eq_mass_sup_sub_inf]; exact dist_nonneg)

theorem zero_eq_bot : P 0 = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [h.rank_eq, Profile.mass_zero, min_eq_right h.width_nonneg, mul_zero]
  exact R.rank_nonneg _

private theorem zero_width (hw : w ≤ 0) (f) : P f = ⊥ := by
  obtain rfl : w = 0 := hw.antisymm h.width_nonneg
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [h.rank_eq, min_eq_left f.mass_nonneg, mul_zero]
  exact R.rank_nonneg _

end IsSlots

variable [Finite G] [DiscreteTopology G]

/-- A lower bound uniform in even the ambient arithmetic, from common
width, multiplier and strip cost bounds. -/
theorem step_bound (r w : ℝ) (C : ℝ → ℝ) {f : Profile G} (hf : f.Step) :
    ∃ e : ℝ, ∀ {R : Arith} {X : R.Bundle} {P : Profile G → X.Cut},
      IsSlots X r w P →
      (∀ ℓ, 0 < ℓ → ℓ ≤ 0.54 → StripBound X r w P ℓ (C ℓ)) →
      (e : EReal) ≤ X.d (P f) := by
  rcases le_or_gt w 0 with hw|hw
  · exact ⟨0, fun h _ => by rw [h.zero_width hw, Arith.Bundle.d_bot, EReal.coe_zero]⟩
  obtain ⟨M, hM⟩ := f.bdd
  let δ := min 0.54 (w / max M 1)
  have hd : 0 < δ := by unfold δ; positivity
  let motive (g : Profile G) :=
    ∃ e : ℝ, ∀ {R : Arith} {X : R.Bundle} {P : Profile G → X.Cut},
      IsSlots X r w P →
      (∀ ℓ, 0 < ℓ → ℓ ≤ 0.54 → StripBound X r w P ℓ (C ℓ)) →
      (e : EReal) ≤ X.d (P g)
  have zero : motive 0 :=
    ⟨0, fun h _ => by rw [h.zero_eq_bot, Arith.Bundle.d_bot, EReal.coe_zero]⟩
  apply hf.induction motive hd zero

  · intro a b hab short g _
    let ℓ := b-a
    let c := f (Multiplicative.ofAdd b, g)
    have hp : 0 < ℓ := sub_pos.mpr hab
    have hℓ : a + ℓ = b := add_sub_cancel ..
    change motive (Profile.colored a b {g} c)
    rcases le_or_gt c 0 with hc|hc
    · have he : Profile.colored a b {g} c = 0 := by
        ext z
        change (Profile.bar _ _ _ _).toFun z = 0
        rw [Profile.coe_bar, max_eq_right hc]
        simp
      rwa [he]
    have hcw : c * ℓ < w := by
      have hcm : c ≤ M := (le_abs_self _).trans (hM _)
      refine (mul_le_mul_of_nonneg_right (hcm.trans (le_max_left M 1)) hp.le).trans_lt ?_
      rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < max M 1)]
      exact short.trans_le (min_le_right ..)
    rw [← hℓ]
    let u := Profile.colored a (a+ℓ) {g} c
    refine ⟨-(r * u.moment * (w + c * C ℓ)), fun h hcst => ?_⟩
    rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg]
    exact hcst ℓ hp (short.le.trans (min_le_left ..)) a c g hc hcw
  · rintro y v _ _ _ _ _ ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e + e', ?_⟩
    intro R X P h hcst
    rw [EReal.coe_add, h.slot_sup]
    exact (add_le_add (he h hcst) (he' h hcst)).trans
      ((X.d_add_d_le _ _).trans (add_le_of_nonpos_right (h.neutral.nonpos _)))

theorem IsSlots.step_rational (h : IsSlots X r w P)
    (hc : WeakCheap X r w P) {f : Profile G} (hf : f.Step) :
    X.Rational (P f) := by
  have h₁ (ℓ : ℝ) : ∃ c, 0 < ℓ → ℓ ≤ 0.54 → StripBound X r w P ℓ c := by
    by_cases hl : 0 < ℓ ∧ ℓ ≤ 0.54
    · obtain ⟨c, h₂⟩ := hc ℓ hl.1 hl.2
      exact ⟨c, fun _ _ => h₂⟩
    · exact ⟨0, fun a b => (hl ⟨a,b⟩).elim⟩
  choose C hC using h₁
  obtain ⟨e, he⟩ := step_bound r w C hf
  exact Arith.Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le (he h hC)).ne'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
