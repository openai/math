module

public import OAI.NumberTheory.ABC.HeightPrice.Spec
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

namespace OAI.NumberTheory.ABC.Effective.Price

open ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)

variable {K X : Type} [Field K] [NumberField K] [Finite X]

local notation "up" => algebraMap (𝓞 K) K

/-! ## Absolute values of the product of the primes -/

private lemma log_primes {ps : Finset ℕ} (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) :
    (ps.card : ℝ) * (1 / 2) ≤ log (↑(∏ ℓ ∈ ps, ℓ)) := by
  have h : 2 ^ ps.card ≤ ∏ ℓ ∈ ps, ℓ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun ℓ hℓ => (hprimes ℓ hℓ).two_le)
  have ht : 1 / 2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

/-- At a finite place the product is no smaller than one of the individual factors, as
at most one can be a nonunit there. -/
private lemma abv_primes {ps : Finset ℕ} (hn : ps.Nonempty)
    (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) (v : FinPlace K) :
    ∃ ℓ : ps, v.abv (↑(∏ p ∈ ps, p)) = v.abv (ℓ.val : K) := by
  obtain ⟨ℓ, hℓ, h⟩ : ∃ ℓ ∈ ps, (v.resPrime.val ∈ ps → v.resPrime.val = ℓ) := by
    by_cases hc : v.resPrime.val ∈ ps
    · exact ⟨_, hc, fun _ => rfl⟩
    · obtain ⟨ℓ, hℓ⟩ := hn
      exact ⟨_, hℓ, fun h => (hc h).elim⟩
  refine ⟨⟨ℓ, hℓ⟩, ?_⟩
  rw [Nat.cast_prod, map_prod]
  refine Finset.prod_eq_single_of_mem ℓ hℓ (fun p hp hne => ?_)
  rw [← map_natCast up]
  refine (v.abv_eq_one_iff _).mpr (fun hmem => ?_)
  obtain rfl := (v.prime_mem_iff p (hprimes p hp)).mp hmem
  exact hne (h hp)

/-! ## Coarse comparison -/

/-- One application of the price menu, paying a fixed fee. -/
private lemma coarse (P : ColdPrice K) (menu : HeightPrice.Menu P)
    {sites : Finset Plane} {L : Layout Plane X}
    {ps : Finset ℕ} {U : X → 𝓞 K} (V : ps → X → 𝓞 K) (A cost : ℝ)
    (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) (hcount : 10 * A ≤ ps.card)
    (hsites : sites.Nonempty) (hL : L.supp ⊆ sites)
    (hspace : 16 + 8 * log (Nat.card X) ≤ A)
    (habv : ∀ (v : Place K) x, v.abv ((up ∘ U) x) ≤ exp (Gauge.arch v (4 * A)))
    (hcongr : ∀ (ℓ : ps) x, (ℓ.val : 𝓞 K) ∣ U x - V ℓ x)
    (hcost : ∀ ℓ, P.val L (up ∘ V ℓ) ≤ ↑cost) :
    P.val L (up ∘ U) ≤ ↑(cost + (Flat.width sites + 1) * 300) := by
  have hA : 16 ≤ A := by linarith only [hspace, Real.log_natCast_nonneg (Nat.card X)]
  have hn : ps.Nonempty := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (by linarith only [hA, hcount]))

  -- Menu allowance for the error at v: log|M|_v, less A at infinity.
  let M : ℕ := ∏ ℓ ∈ ps, ℓ
  rw [← div_one ((Flat.width sites + 1) * 300)]
  refine menu (h := A) hsites hL zero_lt_one le_rfl (by simpa using hA)
    (by linarith only [hspace])
    ((Gauge.light_log (M : K)).add (Gauge.light_arch (-A))) ?_ ?_ ?_
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    linarith only [hA]
  · exact fun v x => (habv v x).trans (Real.exp_le_exp.mpr
      (Gauge.arch_mono v (by linarith only [hA])))
  · intro v
    cases v with
    | inf w =>
      -- Use U itself as error. log M ≥ 5 A gives room.
      refine ⟨0, by simp, fun x => ?_⟩
      rw [sub_zero]
      refine (habv _ x).trans (Real.exp_le_exp.mpr ?_)
      have hw : Gauge.IsArch (Place.inf w) := by simp
      rw [Gauge.arch_eq hw, Gauge.arch_eq hw]
      change 4 * A ≤ log (w ↑M) + -A
      rw [w.map_natCast]
      have h : (ps.card : ℝ) * (1 / 2) ≤ log M := log_primes hprimes
      linarith only [hcount, h]
    | fin w =>
      -- The error has entries divisible by ℓ, hence abs. value at most |ℓ|_w = |M|_w.
      obtain ⟨ℓ, e⟩ := abv_primes hn hprimes w
      refine ⟨_, hcost ℓ, fun x => ?_⟩
      rw [Gauge.arch_eq_zero (by simp), add_zero]
      refine le_trans ?_ (Real.le_exp_log _)
      obtain ⟨z, hz⟩ := hcongr ℓ x
      change w.abv (up (U x) - up (V ℓ x)) ≤ w.abv ↑M
      rw [← map_sub, hz, map_mul, map_natCast, map_mul]
      exact (mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one z)).trans_eq e.symm

/-! ## Amplification -/

omit [NumberField K] [Finite X] in
private lemma map_tpow (U : X → 𝓞 K) (n : ℕ) :
    up ∘ tpow U n = tpow (up ∘ U) n :=
  funext fun _ => map_prod _ _ _

omit [Finite X] in
private lemma dvd_tpow {R : Type} [CommRing R] {u v : X → R} {d : R}
    (h : ∀ x, d ∣ u x - v x) {n : ℕ} (y : Fin n → X) :
    d ∣ tpow u n y - tpow v n y := by
  change d ∣ ∏ i, u (y i) - ∏ i, v (y i)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl (fun i _ =>
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h (y i))))

omit [Finite X] in
private lemma abv_tpow {U : X → 𝓞 K} {A : ℝ} (v : Place K)
    (h : ∀ x, v.abv ((up ∘ U) x) ≤ exp (Gauge.arch v (4 * A)))
    {n : ℕ} (y : Fin n → X) :
    v.abv ((up ∘ tpow U n) y) ≤ exp (Gauge.arch v (4 * (n * A))) := by
  rw [map_tpow]
  change v.abv (∏ i, (up ∘ U) (y i)) ≤ _
  rw [map_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun i _ => h (y i))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
    ← Gauge.arch_const_mul, mul_left_comm (n : ℝ)]

/-- Price transfer from many integral congruences (`lem:price-transfer`, specialized and with
different constants). Among a sufficiently large set of primes there is one whose replacement
tensor retains nearly the entire price. As usual, `real` is assigned the dummy value zero on the
zero tensor; in our use, all the relevant tensors are nonzero. -/
public theorem transfer (P : ColdPrice K) (menu : HeightPrice.Menu P)
    (sites : Finset Plane) (L : Layout Plane X) (ps : Finset ℕ)
    (U : X → 𝓞 K) (V : ps → X → 𝓞 K) (A c : ℝ)
    (hprimes : ∀ ℓ ∈ ps, Nat.Prime ℓ) (hc : 0 < c)
    (hcount : (1 + (Flat.width sites + 1) * 300 / c) * (10 * A) ≤ (ps.card : ℝ))
    (hsites : sites.Nonempty) (hL : L.supp ⊆ sites)
    (hne : up ∘ U ≠ 0)
    (hspace : 16 + 8 * log (Nat.card X) ≤ A)
    (habv : ∀ (v : Place K) x, v.abv ((up ∘ U) x) ≤ exp (Gauge.arch v (4 * A)))
    (hcongr : ∀ (ℓ : ps) x, (ℓ.val : 𝓞 K) ∣ U x - V ℓ x) :
    ∃ ℓ : ps, P.real L (up ∘ U) ≤ P.real L (up ∘ V ℓ) + c := by
  -- Cost the fixed fee once for an n-fold tensor power.
  let fee := (Flat.width sites + 1) * 300
  let n := ⌊fee / c⌋₊ + 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos _
  have hfee : fee < n * c := (div_lt_iff₀ hc).mp (by
    simpa [n] using Nat.lt_floor_add_one (fee / c))
  have hmany : 10 * (n * A) ≤ ps.card := by
    rw [mul_left_comm]
    have hw := P.width_nonneg sites hsites
    have h : (n : ℝ) ≤ 1 + fee / c := by
      rw [add_comm]
      simp only [n, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
      exact Nat.floor_le (by unfold fee; positivity)
    exact (mul_le_mul_of_nonneg_right h (by
      linarith only [hspace, Real.log_natCast_nonneg (Nat.card X)])).trans hcount
  have hsize : 16 + 8 * log (Nat.card (Fin n → X)) ≤ n * A := by
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
    linear_combination (n : ℝ) * hspace + 16 * hn

  by_contra! h
  have low (ℓ : ps) :
      P.val (L.pow n) (up ∘ tpow (V ℓ) n) ≤ ↑(n * (P.real L (up ∘ U) - c)) := by
    rw [map_tpow, P.val_tpow, ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact nsmul_le_nsmul_right ((P.val_le_real ..).trans
      (WithBot.coe_le_coe.mpr (le_sub_iff_add_le.mpr (h ℓ).le))) _
  have high := coarse P menu (U := tpow U n) (fun ℓ => tpow (V ℓ) n)
    (n * A) (n * (P.real L (up ∘ U) - c))
    hprimes hmany hsites ((L.supp_pow n).trans hL) hsize
    (fun v => abv_tpow v (habv v))
    (fun ℓ => dvd_tpow (hcongr ℓ))
    low
  rw [map_tpow, P.val_tpow, P.val_eq_real _ hne, ← WithBot.coe_nsmul,
    WithBot.coe_le_coe, nsmul_eq_mul] at high
  unfold fee at hfee
  linarith only [high, hfee]

end OAI.NumberTheory.ABC.Effective.Price
