module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw

/-! Twisted S-depleted nonvanishing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open Common Filter DirichletCharacter
open Nat (Primes)

private theorem product {d m : ℕ} (ψ : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ m) :
    ∃ ξ : DirichletCharacter ℂ (d*m), ∀ n : ℕ, ξ n = ψ n * χ n := by
  let f := changeLevel (dvd_mul_right d m) ψ * changeLevel (dvd_mul_left m d) χ
  refine ⟨f, fun n => ?_⟩
  suffices ∀ n : ℤ, f n = ψ n * χ n from by simpa using this n
  intro i
  by_cases h : IsCoprime i ((d*m:ℕ) : ℤ)
  · rw [show f = _ * _ from rfl, MulChar.mul_apply,
      changeLevel_eq_cast_of_dvd' _ _ h,changeLevel_eq_cast_of_dvd' _ _ h]
  · rw [(DirichletCharacter.apply_eq_zero_iff ..).mpr h]
    symm
    by_contra! hn
    apply h
    rw [Nat.cast_mul]
    exact IsCoprime.mul_right ((DirichletCharacter.apply_ne_zero_iff ..).mp
      (left_ne_zero_of_mul hn)) ((DirichletCharacter.apply_ne_zero_iff ..).mp
      (right_ne_zero_of_mul hn))

theorem rohrTw (E : EC ℚ) (p : ℕ) [Fact p.Prime] (d : ℕ) [NeZero d] :
    ∀ᶠ k : ℕ in atTop, ∀ (ψ : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ (p^k)),
      χ.IsPrimitive → ∀ (S : Finset Primes) (u : Primes → ℂ),
        (∀ q : Primes, q ∉ S → u q = ψ q.val * χ q.val) → E.twS S u ≠ 0 := by
  filter_upwards [E.rohrlich p d] with k hk ψ χ hχ S u hu
  obtain ⟨ξ,hξ⟩ := product ψ χ
  let c (q : Primes) := ξ q.val
  have a : E.twS ∅ c = E.hue ξ 1 :=
    E.twS_eq ξ (by simp [c]) _ (fun x _ => (E.differentiable_hue ξ).analyticAt _)
      (fun _ h => E.hasSum_hue ξ h)
  rw [E.twS_congr (v:=c) (fun q h => (hu q h).trans (hξ _).symm),
    E.twS_mono (Finset.empty_subset S) (fun q _ => ξ.norm_le_one _), a]
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun q _ => E.aeval_eulerPoly_ne_zero q (ξ.norm_le_one _)))
    (hk ψ χ hχ _ ξ hξ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
