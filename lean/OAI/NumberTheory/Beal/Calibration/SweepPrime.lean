module

public import OAI.NumberTheory.Beal.Calibration.SweepSetup
public import OAI.NumberTheory.Beal.Residue
import OAI.NumberTheory.Beal.Residue.Norm
import Mathlib.NumberTheory.Bertrand
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

public section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

open OAI.NumberTheory.Transcendence.Arith Filter

namespace Sweep

/-- Desired properties of a sweep place. -/
structure PrimeOK (g : Rate) (v : FinPlace K) : Prop where
  large : exp (2 * g.r 70000) ≤ v.resPrime.val
  small : ∀ (σ : K →+* ℂ) (z : ModO K (v.resPrime.val ^ 2)),
    ‖σ (ModO.rep (RingOfIntegers.basis K) z)‖ ≤ exp (g.r 490000)

variable {g : Rate} {v : FinPlace K}

theorem PrimeOK.hi (hp : PrimeOK g v) :
    exp (g.r 70000) ≤ exp (-(g.r 70000)) * v.resPrime.val := by
  have : exp (g.r 70000) = exp (-(g.r 70000)) * exp (2 * g.r 70000) := by
    rw [← exp_add]
    congr 1
    ring
  rw [this]
  gcongr
  exact hp.large

private theorem place_exists (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ v : FinPlace K, x < v.resPrime.val ∧ (v.resPrime.val : ℝ) ≤ 2 * x := by
  obtain ⟨p, hp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.floor_pos.mpr hx).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ : PPlace K p := Classical.ofNonempty
  refine ⟨v, ?_⟩
  rw [hv]
  have h0 : 0 ≤ x := zero_le_one.trans hx
  refine ⟨(Nat.floor_lt h0).mp p₁, ?_⟩
  trans 2 * (⌊x⌋₊ : ℝ)
  · exact_mod_cast p₂
  · gcongr
    exact Nat.floor_le h0

private theorem scale_gap (g : Rate) : 6 * g.r 70000 ≤ g.r 490000 := by
  calc
    _ ≤ g.r 1 * g.r 70000 := by gcongr; exact (by norm_num : (6 : ℝ) ≤ 10^30).trans g.big.le
    _ = g.r (1 + 70000) := (g.r_add ..).symm
    _ ≤ _ := g.r_strictMono.monotone (by decide)

theorem prime_exists (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∀ᶠ g : Rate in atTop, ∃ v : FinPlace K, N < v.resPrime.val ∧ PrimeOK g v := by
  let C := ModO.repConstant (RingOfIntegers.basis K)
  have ht : Tendsto (fun g : Rate => exp (2 * g.r 70000)) atTop atTop :=
    tendsto_exp_atTop.comp ((Rate.tendsto_atTop (by norm_num)).const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ)),
    ht.eventually (eventually_ge_atTop (4 * C))] with g hg hc
  obtain ⟨v, hv, hv'⟩ := place_exists K
    (show 1 ≤ exp (2 * g.r 70000) from one_le_exp_iff.mpr (by positivity))
  refine ⟨v, Nat.cast_lt.mp (hg.trans_lt hv), hv.le, fun σ z => ?_⟩
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  calc
    _ ≤ C * ((v.resPrime.val ^ 2 : ℕ) : ℝ) := ModO.norm_rep_le ..
    _ ≤ C * (2 * exp (2 * g.r 70000)) ^ 2 := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv' _) (ModO.repConstant_nonneg _)
    _ = (4 * C) * exp (2 * g.r 70000) ^ 2 := by ring
    _ ≤ exp (2 * g.r 70000) * exp (2 * g.r 70000) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (6 * g.r 70000) := by rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ exp (g.r 490000) := exp_le_exp.mpr (scale_gap g)

end Sweep
end OAI.NumberTheory.Beal.Calibration
