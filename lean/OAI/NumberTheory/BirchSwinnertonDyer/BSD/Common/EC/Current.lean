module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Dividend
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Integral one-sided bound at large primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

open PowerSeries

/-- Global payment from height-one testing. Denominators avoid (X),
to have at least one test. -/
lemma pay_of_height {T : Submonoid (Λ p)} (hc : ∀ t ∈ T, constantCoeff t ≠ 0)
    {U : Type*} {x y : U → Λ p}
    (h : ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → T ≤ v.primeCompl →
      Pay v.primeCompl x y) : Pay T x y := by
  apply Pay.of_primes
  intro v hv hvp le
  by_cases b : v = ⊥
  · subst v
    let q := Ideal.span {(X : Λ p)}
    have : q.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr X_prime
    have high : q.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero) X_prime.not_isUnit
    have tq : T ≤ q.primeCompl := by
      intro t ht e
      apply hc _ ht
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp e
      simp
    exact (h q high tq).mono (fun _ hn e => hn ((bot_le (a := q)) e))
  refine h v ?_ le
  obtain ⟨⟨a,ha⟩⟩ := hvp
  change v = Ideal.span {a} at ha
  subst v
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (mt Ideal.span_singleton_eq_bot.mpr b))
    (mt Ideal.span_singleton_eq_top.mpr hv.ne_top)

theorem current_eventually (E : EC ℚ) : ∀ᶠ p in cofinite, E.Current p := by
  filter_upwards [E.eventually_sponsored, E.eventually_dividend] with p ef pay S τ y D hs hy hd
  obtain ⟨_, z, hz, ⟨b,rfl⟩, _⟩ := ef S τ y hs hy
  have hz' := hz.scale b⁻¹.isUnit.ne_zero
  rw [Units.inv_mul] at hz'
  obtain ⟨a, ha, h, he⟩ := pay_of_height (T := ⊥)
    (by intro t ht; rw [show t = 1 from ht, map_one]; exact one_ne_zero)
    (fun v _ hh _ => pay τ v hh S hz' hd)
  simp_rw [show a = 1 from ha, one_mul] at he
  exact ⟨_, _, hd, hz', he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
