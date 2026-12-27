module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Walkthrough: cohomological pole formula

How to combine `SpreadGoal` and `TateGoal`. Everything here derived
**just from these two goals**.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open Abelian Trace

variable {k : Type} [Field k] {X : Scheme.{0}}

private lemma attain (S : SpreadGoal) (fg : Fg k)
    (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f]
    (twist : Option (Rho (Galois k))) (ha : twist.elim True (fun τ => τ.Artin)) :
    ∃ (U : Scheme.{0}) (η : Spec (.of k) ⟶ U) (Y : Scheme.{0}) (g : Y ⟶ U),
      Model η ∧ Spread f η g ∧ twist.elim True (fun τ => ∀ x : CP U, Unram η τ x) := by
  obtain ⟨_, _, model⟩ := S.exists_model k fg
  obtain ⟨U, η, _, g, sub, spread, _⟩ := (S.model _ _ _ model).spread X f X
  cases twist with
  | none => exact ⟨_, _, _, _, sub.1, spread, trivial⟩
  | some τ =>
    obtain ⟨_, _, ⟨model', i, _, comm⟩, unram⟩ := (S.model _ _ _ sub.1).artin τ ha
    subst η
    obtain ⟨_, _, h⟩ := spread
    exact ⟨_, _, _, pullback.snd g i, model',
      ⟨inferInstance, inferInstance, h.of_comp (.pb ..)⟩, fun x => unram x⟩

private lemma realize (S : SpreadGoal)
    {twist : Option (Rho (Galois k))} (ha : twist.elim True (fun τ => τ.Artin))
    {U Y : Scheme.{0}} {η : Spec (.of k) ⟶ U} (m : Model η)
    {f : X ⟶ Spec (.of k)} {g : Y ⟶ U} (hg : Spread f η g)
    (hu : twist.elim True (fun τ => ∀ x : CP U, Unram η τ x))
    {w : ℕ} {Λ : Factors U} (hΛ : Fibers g w Λ)
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] (hne : ringChar k ≠ ℓ.val)
    {V : Rho (Galois k)} (hV : Computes f w ℓ V) :
    Good (twist.elim Λ (fun τ => twisted η τ Λ)) w ∧
      Realizes η ℓ (twist.elim V V.tprod) (twist.elim Λ (fun τ => twisted η τ Λ)) := by
  have onM := S.model _ _ _ m
  have := hg.1
  have := hg.2.1
  have good := (onM.fibers Y g w).2 Λ hΛ
  have real := (onM.compatible _ _ _ _ hg _ _ hΛ ℓ hne V hV).1
  cases twist with
  | none => exact ⟨good, real⟩
  | some τ =>
    obtain ⟨a, b, _⟩ := onM.twisting τ ha hu Λ
    exact ⟨a w good, b ℓ V real⟩

/-- Pole formula and independence over all models, packaged.
Pass `none` as `twist` for the untwisted result; pass `some τ` to twist
by an Artin representation. I.e., `twist.elim a (fun τ => ...)` means
"a if untwisted, and ... if twist by τ". -/
theorem cohomological_pole_formula
    (S : SpreadGoal) (T : TateGoal)
    (fg : Fg k) (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f]
    (w : ℕ) (twist : Option (Rho (Galois k))) (ha : twist.elim True (fun τ => τ.Artin)) :
    -- Admissible spreads exist.
    (∃ (U : Scheme.{0}) (η : Spec (.of k) ⟶ U) (Y : Scheme.{0}) (g : Y ⟶ U),
      Model η ∧ Spread f η g ∧ twist.elim True (fun τ => ∀ x : CP U, Unram η τ x)) ∧
    -- Common edge and order function.
    ∃ (s : ℝ) (m : ℂ → ℕ),
      (CharZero k → ∀ z, m z ≠ 0 → z = s ∧ Even w) ∧
      -- Cohomological calculation of m(s) in even degree.
      (∀ ℓ : Nat.Primes, ringChar k ≠ ℓ.val →
        Nonempty (Algebra ℚ_[ℓ] ℂ) ∧
        ∀ [Algebra ℚ_[ℓ] ℂ],
          (∃ V, Computes f w ℓ V) ∧
          (∀ V, Computes f w ℓ V →
            ∀ j : ℕ, w = 2*j → m s = tateDim (twist.elim V V.tprod) ℓ j)) ∧
      -- Pole results on all admissible spreads.
      (∀ (U : Scheme.{0}) (η : Spec (.of k) ⟶ U) (Y : Scheme.{0}) (g : Y ⟶ U),
        Model η → Spread f η g → twist.elim True (fun τ => ∀ x : CP U, Unram η τ x) →
        edge U w = s ∧
        (∃! Λ, Fibers g w Λ) ∧
        (∀ Λ, Fibers g w Λ →
          ∀ n, HasOrders (twist.elim Λ (fun τ => twisted η τ Λ)) w n ↔ n = m)) := by
  refine ⟨attain S fg f twist ha, ?_⟩

  -- Choose one spread and prime to get candidate orders.
  obtain ⟨U, η, Y, g, model, hg, hu⟩ := attain S fg f twist ha
  have onM := S.model _ _ _ model
  have := model.ft
  have := model.integral
  have := hg.1
  have := hg.2.1
  obtain ⟨Λ, hΛ⟩ := (onM.fibers Y g w).1.exists
  have := onM.countable
  obtain ⟨ℓ, hne⟩ : ∃ ℓ : Nat.Primes, ringChar k ≠ ℓ.val := by
    obtain ⟨p, hlt, hp⟩ := Nat.exists_infinite_primes (ringChar k + 1)
    exact ⟨⟨p, hp⟩, Nat.ne_of_lt hlt⟩
  obtain ⟨_⟩ := S.coeff ℓ
  obtain ⟨V, hV⟩ := (S.cohomology k X f w ℓ hne).1
  obtain ⟨good, real⟩ := realize S ha model hg hu hΛ hne hV
  obtain ⟨m, hm, shape, _⟩ := T.2 _ _ _ _ _ _ _ model hne real good
  refine ⟨edge U w, m, shape, ?_, ?_⟩

  · -- Vary the prime / coefficients / representation. Same spread, so identical product.
    intro p hp
    refine ⟨S.coeff p, ?_⟩
    intro _
    refine ⟨(S.cohomology k X f w p hp).1, ?_⟩
    intro W hW
    have realW := (realize S ha model hg hu hΛ hp hW).2
    obtain ⟨n, hn, _, formula⟩ := T.2 _ _ _ _ _ _ _ model hp realW good
    have refl := onM.matching U η model ℓ ℓ _ _ _ _ real real ⟨.refl _⟩
    have eq := (T.1 _ _ _ _ w _ _ good.1 good.1 refl hm hn).2
    rw [eq]
    exact formula

  · -- Vary the spread. Same representation realizes, so factors match.
    intro U' η' Y' g' model' hg' hu'
    have := model'.ft
    have := model'.integral
    have := hg'.1
    have := hg'.2.1
    have unique := ((S.model _ _ _ model').fibers Y' g' w).1
    obtain ⟨Λ', hΛ'⟩ := unique.exists
    obtain ⟨good', real'⟩ := realize S ha model' hg' hu' hΛ' hne hV
    obtain ⟨n, hn, _⟩ := T.2 _ _ _ _ _ _ _ model' hne real' good'
    have matchesHere := onM.matching U' η' model' ℓ ℓ _ _ _ _ real real' ⟨.refl _⟩
    obtain ⟨hdim, hmn⟩ := T.1 _ _ _ _ w _ _ good.1 good'.1 matchesHere hm hn
    refine ⟨by unfold edge; rw [hdim], unique, ?_⟩
    intro Λ'' hΛ'' n'
    rw [unique.unique hΛ'' hΛ']
    exact ⟨fun h => (T.1 _ _ _ _ w _ _ good.1 good'.1 matchesHere hm h).2.symm,
      fun h => by rw [h, hmn]; exact hn⟩

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
