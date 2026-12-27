module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Power
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff

/-!
# Power specialization

Read Euler factors at the power in ℚ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

def dues (E : EC ℚ) (S : Finset Primes) (j : ℤ) : ℚ :=
  ∏ q ∈ S, E.pFactor q j

def cash (p : Primes) (n : ℕ) : Λ p →+* ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).comp (weight p n)

variable (E : EC ℚ) (p : Primes) (n : ℕ)

lemma weight_base (a : ℤ_[p]) : weight p n (algebraMap ℤ_[p] _ a) = a :=
  weight_C _ _ _

lemma weight_wind (g) : weight p n (wind (p := p) n g) = (cyc ℚ p g).val ^ n := by
  simpa using! weight_gal p n g

lemma cash_base (a : ℤ_[p]) : cash p n (algebraMap ℤ_[p] _ a) = a :=
  congrArg (algebraMap ℤ_[p] ℚ_[p]) (weight_base p n a)

lemma cash_wind (g) :
    cash p n (wind (p := p) n g) = ((cyc ℚ p g).val : ℚ_[p]) ^ n := by
  rw [cash, RingHom.comp_apply, weight_wind, map_pow]; rfl

lemma weight_gear :
    pushM (weight p n) (E.gear p (wind n)) = (E.cof.shift n).act p :=
  (E.pushM_gear_ring p _ _ (weight_base p n)).trans (E.gear_eq_shift (weight_wind p n))

lemma cash_gear :
    pushM (cash p n) (E.gear p (wind n)) = (E.cof.shift n).actQ p :=
  (E.pushM_gear_ring p _ _ (cash_base p n)).trans (E.gear_eq_shiftQ (cash_wind p n))

lemma cash_token {q : Primes} (hq : q ≠ p) :
    cash p n (E.token p (wind n) q) = E.pFactor q (-(n:ℤ)) := by
  have h : ((cyc ℚ p) (ratPlace q).arithFrob).val = q.val := cyc_arithFrob _ hq
  have h0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  rw [E.map_token_field _ hq, cash_wind, h, PadicInt.coe_natCast, pFactor_eq, neg_neg,
    zpow_sub₀ h0, zpow_natCast, zpow_one]
  rw [show ∀ r : ℚ, (r : ℚ_[p]) = algebraMap ℚ ℚ_[p] r by simp, ← Polynomial.aeval_algebraMap_apply]
  rw [map_div₀, map_pow, map_natCast]

lemma cash_fare (S : Finset Primes) :
    cash p n (E.fare p (wind n) S) = E.dues (S.erase p) (-(n:ℤ)) := by
  rw [fare_def, map_prod, dues, Rat.cast_prod]
  exact Finset.prod_congr rfl fun _ hq => E.cash_token p n (Finset.mem_erase.mp hq).1

variable {p}

/-- The integral second column at power specialization. -/
def wound (E : EC ℚ) (S : Finset Primes) (n : ℕ) (z : Γ → E.cofShape → Λ p) :
    Γ → E.cofShape → ℤ_[p] :=
  rinse (weight p n) (E.fare p (wind (n : Branch p)) S • z)

variable {E n} {S T : Finset Primes} {y : E.cofShape → ℤ} {b : ℤ_[p]}
  {z : Γ → E.cofShape → Λ p}

lemma Kato.wound_relative (hk : E.Kato S n y b z) :
    Relative S ((E.cof.shift n).act p) (E.wound T n z) := by
  rw [← weight_gear]
  exact (hk.relative.smul _).push (continuous_weight p n)

lemma dues_erase (hp : p ∈ S) (j : ℤ) :
    E.dues (S.erase p) j * E.pFactor p j = E.dues S j := Finset.prod_erase_mul _ _ hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
