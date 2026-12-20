module
public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.C02.Angle

open Filter Topology Real
noncomputable section

public structure Rail where
  /-- Panel half-width in angular log coordinate. -/
  R : ℝ
  wide : 10^6 ≤ R
  /-- Target repetitions and their dilations. -/
  I : Slot
  d : I → ℕ+
  /-- Source packets and their dilations. -/
  J : Slot
  L : J → ℕ+
  /-- Cardinality overhead. -/
  overhead : (Fintype.card J : ℝ) ≤ (1 + R⁻¹) * Fintype.card I
  /-- Shift into the common source layer, with upward snapping. -/
  shift : ∀ c : ℝ, exp (-R) ≤ c → c ≤ 1 →
    ∃ f : I ↪ J, ∀ i,
      c * d i ≤ L (f i) ∧ (L (f i) : ℝ) ≤ (1 + R⁻¹) * (c * d i)

namespace Rail

private def car (n : ℕ) (hn : 0 < n) (N i : ℕ) : ℕ+ :=
  ⟨(n+1)^(N-i) * n^i, mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos hn _)⟩


private theorem car_ratio (n : ℕ) (hn : 0 < n) (N i k : ℕ) (h : i+k ≤ N) :
    (car n hn N i : ℝ) = (1 + (n : ℝ)⁻¹)^k * car n hn N (i+k) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change (((n+1)^(N-i) * n^i : ℕ) : ℝ) =
    _ * (((n+1)^(N-(i+k)) * n^(i+k) : ℕ) : ℝ)
  push_cast
  rw [show N-i = (N-(i+k)) + k by omega, pow_add, pow_add]
  calc
    _ = ((n+1:ℝ)^(N-(i+k))) * ((1 + (n : ℝ)⁻¹) * n)^k * (n:ℝ)^i := by
      rw [show (1 + (n : ℝ)⁻¹) * n = n + 1 by cash]
    _ = _ := by rw [mul_pow]; ring


/-- Arbitrarily long panels. -/
public theorem exists_R (n : ℕ) (h : (10:ℝ)^6 ≤ n) : ∃ G : Rail, G.R = n := by
  have hn' : 0 < (n : ℝ) := by cash
  have hn : 0 < n := by exact_mod_cast hn'
  let q := 1 + (n : ℝ)⁻¹
  have hq : 1 < q := by cash
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (exp (↑n)) hq
  -- m extra cars suffice for all shifts. Spread the expense by
  -- making the base train sufficiently long.
  let N := n*m + 1
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  have : NeZero (N+m) := ⟨by unfold N; omega⟩
  refine ⟨{
    R := n, wide := h,
    I := .of (Fin N),
    d := fun i => car n hn (N+m) i.val,
    J := .of (Fin (N+m)),
    L := fun j => car n hn (N+m) j.val,
    overhead := ?_, shift := ?_ }, rfl⟩
  · change (Fintype.card (Fin (N+m)) : ℝ) ≤ _ * Fintype.card (Fin N)
    simp only [Fintype.card_fin, N]
    push_cast
    cash
  change ∀ c : ℝ, _ → _ →
    ∃ f : Fin N ↪ Fin (N+m), ∀ i : Fin N,
      c * car n hn (N+m) i.val ≤ car n hn (N+m) (f i).val ∧
      (car n hn (N+m) (f i).val : ℝ) ≤ q * (c * car n hn (N+m) i.val)
  intro c lc uc
  have e := exp_pos (-(n : ℝ))
  have pc := e.trans_le lc
  have ci := inv_anti₀ e lc
  rw [exp_neg, inv_inv] at ci
  obtain ⟨k, lk, uk⟩ := exists_nat_pow_near (show 1 ≤ c⁻¹ by cash) hq
  have km : k < m := (pow_lt_pow_iff_right₀ hq).mp (lk.trans_lt (ci.trans_lt hm))
  rw [pow_succ] at uk
  refine ⟨⟨fun i => ⟨i.val+k, Nat.add_lt_add i.isLt km⟩, ?_⟩, ?_⟩
  · intro i j eq
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val eq))
  · intro i
    rw [car_ratio n hn (N+m) i.val k (Nat.add_lt_add i.isLt km).le]
    let z : ℝ := car n hn (N+m) (i.val+k)
    have hz : 0 < z := Nat.cast_pos.mpr (car ..).pos
    change c * (q ^ k * z) ≤ z ∧ z ≤ q * (c * (q ^ k * z))
    rw [← mul_assoc c, ← mul_assoc q]
    constructor
    · exact mul_le_of_le_one_left hz.le (by cash -zeta only [lk, pc])
    · exact le_mul_of_one_le_left hz.le (by cash -zeta only [uk, pc])


/-- Growth conditions, used only to arrange small logarithmic losses and
narrow angles. -/
public structure Slow (G : Rail) (n : ℕ+) : Prop where
  panel_pow : G.R^4 ≤ n
  icard : Fintype.card G.I ≤ (n : ℕ)
  jcard : Fintype.card G.J ≤ (n : ℕ)
  d_le : ∀ i, G.d i ≤ n
  L_le : ∀ j, G.L j ≤ n

private theorem slow_ev (G : Rail) : ∀ᶠ n in atTop, G.Slow n := by
  have bound (k : ℕ) : ∀ᶠ n : ℕ+ in atTop, k ≤ (n : ℕ) :=
    (eventually_ge_atTop (⟨k+1, Nat.succ_pos _⟩ : ℕ+)).mono
      fun n hn => (Nat.le_succ _).trans hn
  have d : ∀ᶠ n in atTop, ∀ i, G.d i ≤ n :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  have l : ∀ᶠ n in atTop, ∀ j, G.L j ≤ n :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [bound ⌈G.R^4⌉₊, bound (Fintype.card G.I),
    bound (Fintype.card G.J), d, l] with n p i j d' l'
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr p), i, j, d', l'⟩


private theorem exists_rails : ∃ g : ℕ+ → Rail,
    (∀ᶠ n in atTop, (g n).Slow n) ∧ Tendsto (fun n => (g n).R) atTop atTop := by
  classical
  -- diagonal choice to slow panel growth
  have many (k : ℕ) : ∃ G : Rail, (k : ℝ) ≤ G.R := by
    obtain ⟨G,hG⟩ := exists_R (10^6+k) (by push_cast; cash)
    exact ⟨G, by rw [hG]; push_cast; cash⟩
  choose g hg using many
  let idx (n : ℕ+) := Nat.findGreatest (fun k => (g k).Slow n) n
  refine ⟨fun n => g (idx n), ?_, tendsto_atTop.mpr ?_⟩
  · exact (slow_ev (g 0)).mono fun n h =>
      Nat.findGreatest_spec (P := fun k => (g k).Slow n) (Nat.zero_le _) h
  · intro b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop (⟨k+1, Nat.succ_pos _⟩ : ℕ+),
      slow_ev (g k)] with n hn hs
    have : k ≤ idx n :=
      Nat.le_findGreatest (P := fun k => (g k).Slow n)
        ((Nat.le_succ k).trans hn) hs
    exact hk.le.trans ((Nat.cast_le.mpr this).trans (hg _))

end Rail

/-- Fixed sequence used for the radial repetitions. -/
public def rails : ℕ+ → Rail := Rail.exists_rails.choose

public theorem rails_slow : ∀ᶠ n in atTop, (rails n).Slow n :=
  Rail.exists_rails.choose_spec.1

public theorem rails_widen : Tendsto (fun n => (rails n).R) atTop atTop :=
  Rail.exists_rails.choose_spec.2

end

end OAI.NumberTheory.BSD.C02.Angle
