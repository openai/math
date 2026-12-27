module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger

/-!
# Quoting determinant norms

Weights, arithmetic progressions and power closure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter Topology

def rate (p : Primes) (v : ℤ) : ℝ := (p.val : ℝ) ^ (-v)

variable {p : Primes}

lemma rate_pos (p : Primes) (v : ℤ) : 0 < rate p v :=
  zpow_pos (by exact_mod_cast p.prop.pos) _

lemma rate_ne (v : ℤ) : rate p v ≠ 0 :=
  zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)

lemma rate_zero (p : Primes) : rate p 0 = 1 := by simp [rate]

lemma rate_inj {a b : ℤ} : rate p a = rate p b ↔ a = b := by
  simp [rate, (zpow_right_strictMono₀ (show 1 < (p.val : ℝ) by exact_mod_cast p.prop.one_lt)).injective.eq_iff]

lemma rate_sub (p : Primes) (a b : ℤ) : rate p (a - b) = rate p a / rate p b := by
  rw [rate, rate, rate, ← zpow_sub₀ (by exact_mod_cast p.prop.ne_zero)]
  congr 1
  abel

lemma rate_val {a : ℤ_[p]} (ha : a ≠ 0) : rate p a.valuation = ‖a‖ :=
  (PadicInt.norm_eq_zpow_neg_valuation ha).symm

lemma associated_of_norm {a b : ℤ_[p]} : ‖a‖ = ‖b‖ ↔ Associated b a := by
  by_cases hb : b = 0
  · simp [hb, Associated, eq_comm (a := a)]
  constructor
  · intro he
    have ha : a ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hb)
    have ass (c : ℤ_[p]) (hc : c ≠ 0) : Associated ((p.val : ℤ_[p])^c.valuation) c :=
      ⟨PadicInt.unitCoeff hc, (mul_comm ..).trans (PadicInt.unitCoeff_spec hc).symm⟩
    rw [← rate_val ha, ← rate_val hb, rate_inj, Nat.cast_inj] at he
    exact (ass _ hb).symm.trans (he ▸ ass _ ha)
  · rintro ⟨u,rfl⟩
    rw [norm_mul, PadicInt.isUnit_iff.mp u.isUnit, mul_one]

lemma near_point {x : ℤ_[p]} {h : Λ p} (hne : point p x h ≠ 0) :
    ∀ᶠ t in 𝓝 x, ‖point p t h‖ = ‖point p x h‖ := by
  have hn := Metric.ball_mem_nhds (point p x h) (norm_pos_iff.mpr hne)
  filter_upwards [(continuous_point p h).continuousAt hn] with t ht
  apply Padic.norm_eq_of_norm_sub_lt_right
  rw [← dist_eq_norm]
  exact ht

lemma near_test (x : ℤ_[p]) (h : Λ p) (e : ℝ) :
    ∀ᶠ t in 𝓝 x, ‖point p t h‖ = ‖point p x h‖ ∨
      ‖point p x h‖ = 0 ∧ ‖point p t h‖ ≠ e := by
  by_cases hx : point p x h = 0
  · have hz := norm_eq_zero.mpr hx
    rw [hz]
    by_cases he : e = 0
    · rw [he]
      exact Eventually.of_forall fun t => (em _).imp_right (fun h => ⟨rfl,h⟩)
    have ne : ‖point p x h‖ ≠ e := by rw [hz]; exact Ne.symm he
    filter_upwards [(continuous_point p h).norm.continuousAt.eventually_ne ne] with t ht
    exact Or.inr ⟨rfl,ht⟩
  filter_upwards [near_point hx] with t ht
  exact Or.inl ht

lemma near_ap {P : ℤ_[p] → Prop} {n : ℕ} (hne : ∀ᶠ t in 𝓝 (n : ℤ_[p]), P t) :
    ∃ d : ℕ, 0 < d ∧ (∃ j : ℕ, d = p.val ^ j * period p) ∧ ∀ m : ℕ,
      ((n + d*m : ℕ) : Branch p) = n ∧ P (n + d*m : ℕ) := by
  obtain ⟨δ,hδ,c⟩ := Metric.eventually_nhds_iff.mp hne
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hδ
    (show ‖(p.val : ℤ_[p])‖ < 1 from (PadicInt.norm_lt_one_iff_dvd _).mpr dvd_rfl)
  refine ⟨p.val^j * period p, mul_pos (pow_pos p.prop.pos _) (period_pos p), ⟨j,rfl⟩, fun m => ⟨by simp,?_⟩⟩
  apply c
  rw [dist_eq_norm, Nat.cast_add, add_sub_cancel_left, mul_assoc, Nat.cast_mul, norm_mul,
    Nat.cast_pow, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)) hj

lemma closure_power {P : ℤ_[p] → Prop} (hc : IsClosed {u | P u}) {τ : Branch p}
    (hn : ∀ n : ℕ, 2 ≤ n → (n : Branch p) = τ → P n)
    (k : ℤ) (hk : (k : Branch p) = τ) (u : ℤ_[p]) :
    P (k + period p * u) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (2 - k)
  obtain ⟨v,rfl⟩ : ∃ v : ℤ_[p], u = t + v := ⟨u-t,by abel⟩
  induction v using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    exact hc.preimage
      (show Continuous fun v : ℤ_[p] => k + period p * (t + v) by fun_prop)
  | ih n =>
    let i := k + (period p : ℤ) * (t + (n : ℤ))
    have hi : 2 ≤ i := by
      have le : (t + (n : ℤ)) ≤ (period p : ℤ) * (t + (n : ℤ)) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast period_pos p)
      omega
    have hw : (i.toNat : ℤ_[p]) = k + period p * (t + (n : ℤ_[p])) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; simp [i]
    rw [← hw]
    exact hn i.toNat (by omega) (by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      simpa [i, ZMod.natCast_self] using hk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
