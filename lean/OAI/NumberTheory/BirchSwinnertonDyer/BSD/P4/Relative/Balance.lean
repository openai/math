module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Lambda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# The relative central volume and balancing the shifts at all primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open Common Filter Set Real
open scoped Topology

/-- Arithmetic degree and comparison at every place. -/
structure Shifts (c : Lambda.Class) (A : AV ℚ) [A.BlochSetup] (S : Finset Nat.Primes) (τ : ℝ)
    (ρ : Nat.Primes → ℝ) (t : ℝ) : Prop where
  product : Lambda.cl (Lambda.both ρ t) = c
  arch : τ = 2 * (t + log |A.perG.det|)
  finite : ∀ p : Nat.Primes, ρ p = -(A.selIndex S p : ℝ) * log (p : ℝ)


/-- Log volume sought for half the marked torsion. -/
def quota (A : AV ℚ) (S : Finset Nat.Primes) : ℝ :=
  log (A.B * ‖A.euler.DS S 0‖ * ‖(GS.Gm ℚ).euler.DS S 0‖ ^ A.rank)

/-- Puncture codegree in the marked value. -/
def cost (A : AV ℚ) (S : Finset Nat.Primes) : ℝ :=
  log ‖A.euler.DS S 0‖ + A.rank * log ‖(GS.Gm ℚ).euler.DS S 0‖

lemma quota_eq (A : AV ℚ) [Finite A.Sha] (S : Finset Nat.Primes) :
    quota A S = log A.B + cost A S := by
  have hA := norm_ne_zero_iff.mpr
    (A.eulerCompatible.good.DS_ne_zero (z := 0) (by norm_num) S)
  have hZ := norm_ne_zero_iff.mpr
    ((GS.eulerCompatible_Gm (K := ℚ)).good.DS_ne_zero (z := 0) (by norm_num) S)
  rw [quota, log_mul (mul_ne_zero A.B_ne_zero hA) (pow_ne_zero _ hZ),
    log_mul A.B_ne_zero hA, log_pow, cost, add_assoc]



variable {c : Lambda.Class} {A : AV ℚ} [A.BlochSetup] {S : Finset Nat.Primes}
  {τ : ℝ} {ρ : Nat.Primes → ℝ} {t : ℝ}

lemma Shifts.nonpos (h : Shifts c A S τ ρ t) (hp : Lambda.Plus c) :
    ∀ᶠ p : Nat.Primes in cofinite, A.selIndex S p ≤ 0 := by
  have hx : 0 < log 2 := log_pos (by norm_num)
  rw [← h.product] at hp
  filter_upwards [hp.tail (neg_neg_of_pos hx)] with p hp
  rw [Lambda.both, h.finite, neg_mul, neg_lt_neg_iff] at hp
  by_contra! he
  have hl := log_le_log (by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast p.prop.two_le)
  exact hp.not_ge (hl.trans (le_mul_of_one_le_left (hx.le.trans hl)
    (by exact_mod_cast (show 1 ≤ A.selIndex S p by omega))))


lemma Shifts.volume (h : Shifts c A S τ ρ t) [Finite A.Sha]
    (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    c = Lambda.inc (τ / 2 - quota A S) := by
  rw [← h.product, Lambda.cl_inc_iff, Lambda.hasSum_both_iff]
  rw [h.arch, show 2 * (t + log |A.perG.det|) / 2 - quota A S - t
      = -(quota A S - log |A.perG.det|) by ring]
  exact (A.sel_volume_good g).neg.congr_fun fun p => by rw [h.finite, neg_mul]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
