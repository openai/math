module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Quote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Sieve
import Mathlib.RingTheory.MvPowerSeries.LinearTopology

/-!
# Finite cocycles and critical interpolation

Here is the finite side of the construction at the chosen tower
base, taking the prescribed integer sum of sprays. We include
the integer denominator in the total clearing factor. It will
be nonzero both in critical tests and at positive powers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem

open Common Esis Param Spray P4
open Nat (Primes)

variable {E : EC ℚ} {y : ℤ → E.cofShape → ℤ}

open Common.EC Patch Brand
open scoped PowerSeries.WithPiTopology

structure Smoother (D c : ℕ) : Prop where
  gt : 1 < c
  safe : c.Coprime 6
  level : c ≡ 1 [MOD D]

variable {p : Primes} {M D c d : ℕ}

lemma Smoother.exists (D : ℕ) [NeZero D] : ∃ c, Smoother D c :=
  let ⟨c,hc,h⟩ := suitable_full (dvd_refl D)
  ⟨c,hc.gt,hc.safe,h⟩

lemma Smoother.coprime (hc : Smoother D c) : c.Coprime D := by
  simpa [Nat.Coprime] using hc.level.gcd_eq

lemma Smoother.suitable (hc : Smoother D c) {N} (h : N ∣ D) : Suitable N D c :=
  ⟨hc.gt, hc.safe, hc.coprime, hc.level.of_dvd h⟩

lemma Smoother.cash (hc : Smoother D c) (hp : p.val ∣ D) (t : ℕ) :
    EC.cash p (t+1) (c^2 - (c : Λ p) * wind (p := p) (↑(t+1 : ℕ)) ((knock c)⁻¹)) = sieve t c := by
  rw [map_sub, map_mul, map_pow, map_natCast]
  have h : EC.cash p (t+1) (wind (↑(t+1 : ℕ)) ((knock c)⁻¹)) =
      (EC.cash p (t+1) (wind (↑(t+1 : ℕ)) (knock c)))⁻¹ :=
    inv_eq_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]) |>.symm
  rw [h,cash_wind,cyc_knock (hc.coprime.of_dvd_right hp),PadicInt.coe_natCast,← inv_pow,sieve]
  push_cast
  rw [pow_succ' _ t, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.ne_zero_of_lt hc.gt), one_mul]

namespace Tally

variable (u : Tally E)

def cost (c d : ℕ) (τ : Branch p) : Λ p :=
  (u.b : Λ p) * vaneCost (wind τ) c d

structure Ink (p : Primes) (M D c d : ℕ) : Prop where
  ready : u.Ready M D
  base : p.val ∣ M
  high : p.val ∣ D
  l : Smoother D c
  r : Smoother D d

variable {u}

namespace Ink

variable (k : u.Ink p M D c d)

include k in
lemma job (i) : Job E p (u.s i) u.B M D c d :=
  ⟨k.ready i, k.base, k.l.suitable (k.ready i).base, k.r.suitable (k.ready i).base⟩

include k in
lemma critical {τ : Branch p} {w : Warp p} {f : Λ p →+* ℂ} (hf : Test p (wind τ) w f) :
    f (u.cost c d τ) ≠ 0 := by
  rw [cost,map_mul,map_intCast]
  exact mul_ne_zero (by exact_mod_cast u.ne) (vaneCost_ne hf k.l.gt k.r.gt)

include k in
lemma cash_eq (t : ℕ) :
    cash p (t+1) (u.cost c d ↑(t+1 : ℕ)) =
      ↑((u.b:ℚ) * (sieve t c * sieve t d)) := by
  rw [cost,vaneCost,map_mul,map_mul,k.l.cash k.high,k.r.cash k.high,map_intCast]
  push_cast
  rfl

include k in
lemma cash_ne (t : ℕ) :
    cash p (t+1) (u.cost c d ↑(t+1 : ℕ)) ≠ 0 := by
  rw [k.cash_eq, Rat.cast_ne_zero]
  exact mul_ne_zero u.b_rat (mul_ne_zero (sieve_ne_zero _ k.l.gt) (sieve_ne_zero _ k.r.gt))

variable [NeZero D]

def Prints (τ : Branch p) (z : Γ → E.cofShape → Λ p) : Prop :=
  ∃ w : u.ι → Γ → E.cofShape → Λ p, (∀ i, (k.job i).Permits u.pin (wind τ) (w i)) ∧
    z = ∑ i, (u.w i : Λ p) • w i

lemma linear_topology (p : Primes) : IsLinearTopology (Λ p) (Λ p) := by
  have := Brand.linearTopology p
  change IsLinearTopology (MvPowerSeries Unit ℤ_[p.val]) (MvPowerSeries Unit ℤ_[p.val])
  infer_instance

attribute [local instance] linear_topology Brand.compact

variable [NeZero M]

theorem prints (τ : Branch p) : ∃ z, k.Prints τ z := by
  choose w hw using fun i => (k.job i).permits u.pin (turns_wind M τ)
  exact ⟨_,w,hw,rfl⟩

variable {k} {τ : Branch p} {z : Γ → E.cofShape → Λ p}

/-- Critical law for all such cocycles. -/
theorem Prints.lyric (hz : k.Prints τ z)
    {C : Comb E} (h : u.Plays C) (he : sign τ = C.e) :
    E.Lyric C.y τ (omitAt M) z (u.cost c d τ) := by
  obtain ⟨v,hv,rfl⟩ := hz
  simp_rw [cost, ← h.2, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  refine Lyric.sum _ (fun i => Lyric.smul ?_ _)
  rw [← h.1] at hv
  refine ⟨(hv i).continuous, (hv i).law, ?_⟩
  have hd := (k.ready i).band.extra
  have hc := (hv i).verse (turns_wind M τ) (by rw [wind_conj, he])
  rw [four_clean (k.l.level.of_dvd hd) (k.r.level.of_dvd hd)] at hc
  rw [hit, Int.cast_mul, Int.cast_neg]
  exact hc

end Ink
end Tally
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Anthem
