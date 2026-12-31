module

public import OAI.Geometry.Langlands.EF.Shrink.Estimate.Box
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Integral supply options under squared length domination

Used to invoke the Template principle on a spectral tile.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Estimate

open Finset

variable {D S : Type} [Fintype D] [Fintype S]

structure Prob (p : S → ℝ) : Prop where
  pos : ∀ s, 0 < p s
  le : ∀ s, p s ≤ 1

/-- Weighted energy (surviving on average). -/
def weighted (p : S → ℝ) (y : S → ℕ) : ℝ :=
  ∑ s, p s * (y s : ℝ)^2

/-- Budget for supply options. -/
def budget (S : Type) [Fintype S] (ρ : ℝ) (m : D → ℕ) :=
  1.0001 * (ρ * energy m) + Fintype.card S * (40004 : ℝ)

abbrev Offer (p : S → ℝ) (ρ : ℝ) (m : D → ℕ) :=
  {v : S → ℕ // weighted p (fun s => v s + 1) ≤ budget S ρ m}

theorem young (a b : ℝ) : (a+b)^2 ≤ 1.0001*a^2 + 10001*b^2 := by
  linarith [sq_nonneg (a-10000*b)]

variable {p : S → ℝ}

namespace Prob

variable (hp : Prob p)
include hp

theorem weighted_le (y : S → ℕ) : weighted p y ≤ energy y :=
  sum_le_sum fun s _ => mul_le_of_le_one_left (sq_nonneg _) (hp.le s)

theorem finite_offer (ρ : ℝ) (m : D → ℕ) : Finite (Offer p ρ m) := by
  classical
  choose b hb using fun s => exists_nat_gt (budget S ρ m / p s)
  have bound (v : Offer p ρ m) (s : S) : v.val s < b s := by
    have hv : p s * (v.val s : ℝ) ≤ budget S ρ m := by
      calc
        _ ≤ p s * ((v.val s + 1 : ℕ) : ℝ)^2 := by
          push_cast
          exact mul_le_mul_of_nonneg_left (by nlinarith) (hp.pos s).le
        _ ≤ _ := by
          apply le_trans _ v.prop
          exact single_le_sum (f := fun s => p s * ((v.val s + 1 : ℕ) : ℝ)^2)
            (fun s _ => mul_nonneg (hp.pos s).le (sq_nonneg _)) (mem_univ s)
    have h : (v.val s : ℝ) < b s :=
      lt_of_le_of_lt ((le_div_iff₀' (hp.pos s)).mpr hv) (hb s)
    exact_mod_cast h
  let f (v : Offer p ρ m) (s : S) : Fin (b s) := ⟨_, bound v s⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (funext fun s => congrArg Fin.val (congrFun h s))

private theorem ceil_offer (ρ : ℝ) (m : D → ℕ) (x : S → ℝ) (hx : ∀ s, 0 ≤ x s)
    (he : ∑ s, p s * x s ^ 2 ≤ ρ * energy m) :
    ∃ v : Offer p ρ m, ∀ s, x s ≤ v.val s := by
  refine ⟨⟨fun s => ⌈x s⌉₊, ?_⟩, fun s => Nat.le_ceil _⟩
  calc
    _ ≤ ∑ s, (1.0001 * (p s * x s ^ 2) + 40004) := by
      refine sum_le_sum fun s _ => ?_
      have h : ((⌈x s⌉₊ + 1 : ℕ) : ℝ) ≤ x s + 2 := by
        push_cast
        linarith [Nat.ceil_lt_add_one (hx s)]
      have h2 := (pow_le_pow_left₀ (by positivity) h 2).trans (young ..)
      apply (mul_le_mul_of_nonneg_left h2 (hp.pos s).le).trans
      linarith [hp.le s]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl

variable {ρ : ℝ} (hr : 0 < ρ)
include hr

theorem nonempty_offer (m : D → ℕ) : Nonempty (Offer p ρ m) := by
  obtain ⟨v, _⟩ := hp.ceil_offer ρ m (fun _ => 0) (fun _ => le_rfl) (by
    simpa using mul_nonneg hr.le (energy_nonneg m))
  exact ⟨v⟩

theorem dominate (m : D → ℕ) (d : D → ℝ) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h : ∑ i, d i ^ 2 ≤ ρ * ∑ s, w s ^ 2 / p s) :
    ∃ v : Offer p ρ m, ∑ i, m i * d i ≤ ∑ s, v.val s * w s := by
  let Y := ∑ i, m i * d i
  let Z := ∑ s, w s ^ 2 / p s
  have hsq : Y^2 ≤ (ρ * energy m) * Z := by
    calc
      _ ≤ energy m * ∑ i, d i ^ 2 := sum_mul_sq_le_sq_mul_sq ..
      _ ≤ energy m * (ρ * Z) := mul_le_mul_of_nonneg_left h (energy_nonneg _)
      _ = _ := by ring
  rcases le_or_gt Y 0 with hy | hy
  · obtain ⟨v⟩ := hp.nonempty_offer hr m
    exact ⟨v, hy.trans (sum_nonneg fun s _ => mul_nonneg (by positivity) (hw s))⟩
  have hz : 0 < Z := by
    by_contra! hZ
    exact (pow_pos hy 2).not_ge (hsq.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hr.le (energy_nonneg _)) hZ))
  let r := Y / Z
  let x s := r * (w s / p s)
  have hx (s) : 0 ≤ x s := mul_nonneg (div_nonneg hy.le hz.le)
    (div_nonneg (hw s) (hp.pos s).le)
  have he : ∑ s, p s * x s ^ 2 ≤ ρ * energy m := by
    calc
      _ = ∑ s, r^2 * (w s ^ 2 / p s) := by
        refine sum_congr rfl fun s _ => ?_
        unfold x
        have := hp.pos s
        field_simp
      _ = Y^2 / Z := by
        rw [← mul_sum]
        change (Y/Z)^2 * Z = _
        field_simp
      _ ≤ _ := (div_le_iff₀ hz).mpr hsq
  obtain ⟨v, hv⟩ := hp.ceil_offer ρ m x hx he
  refine ⟨v, ?_⟩
  calc
    _ = r * Z := (div_mul_cancel₀ Y hz.ne').symm
    _ = ∑ s, x s * w s := by
      unfold Z x
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hv s) (hw s)

omit hr

theorem average {n : ℕ} {m : D → ℕ} (v : Fin n → Offer p ρ m) (y : S → ℕ)
    (hy : ∀ s, y s ≤ (∑ j, (v j).val s) + n) :
    weighted p y ≤ (n:ℝ)^2 * budget S ρ m := by
  let f (s) (j) : ℝ := (((v j).val s + 1 : ℕ) : ℝ)
  have h (s) : (y s : ℝ)^2 ≤ n * ∑ j, f s j ^ 2 := by
    have hs : (y s : ℝ) ≤ ∑ j, f s j := by
      unfold f
      push_cast
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hy s
    apply (pow_le_pow_left₀ (by positivity) hs 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (f s)
  calc
    _ ≤ ∑ s, p s * (n * ∑ j, f s j ^ 2) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hp.pos s).le
    _ = n * ∑ j, ∑ s, p s * f s j ^ 2 := by
      conv_rhs => rw [sum_comm, mul_sum]
      exact sum_congr rfl fun s _ => by rw [← mul_sum, mul_left_comm]
    _ ≤ n * ∑ _j : Fin n, budget S ρ m :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (v j).prop) (by positivity)
    _ = _ := by simp [sq, mul_assoc]

end Prob

/-- Bounded demand patterns. -/
abbrev Pattern (D : Type) (K : ℕ) := {m : D → ℕ // ∀ i, m i ≤ K}

theorem finite_pattern (D : Type) [Fintype D] (K : ℕ) : Finite (Pattern D K) := by
  classical
  let f (m : Pattern D K) (i) : Fin (K+1) := ⟨_, Nat.lt_succ_of_le (m.prop i)⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

private theorem grid {K b : ℕ} (hk : 1 ≤ K) (hb : 0 < b) (x : D → ℕ) :
    ∃ n, 0 < n ∧ b ∣ n ∧ (n:ℝ) ≤ volume x / K + b ∧
    ∃ m : Pattern D K, ∀ i, x i ≤ n * m.val i ∧ n * m.val i ≤ x i + n := by
  let u := volume x / K
  let n := (⌊u/b⌋₊+1)*b
  have bk : 0 < (K:ℝ) := by exact_mod_cast hk
  have bb : 0 < (b:ℝ) := by positivity
  have hu : 0 ≤ u := div_nonneg (volume_nonneg _) bk.le
  have hn : 0 < n := by unfold n; positivity
  refine ⟨n, hn, dvd_mul_left .., ?_, ?_⟩
  · change (n:ℝ) ≤ u+b
    unfold n
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ bb).mp (Nat.floor_le (by positivity))) le_rfl
  · have bn : 0 < (n:ℝ) := by positivity
    have hl : u ≤ n := by
      unfold n
      push_cast
      exact (div_le_iff₀ bb).mp (Nat.lt_floor_add_one _).le
    let m i := ⌈(x i:ℝ)/n⌉₊
    have hm i : m i ≤ K := Nat.ceil_le.mpr ((div_le_iff₀ bn).mpr <|
      (show (x i:ℝ) ≤ volume x from
        single_le_sum (f := fun i => (x i:ℝ)) (fun _ _ => by positivity) (mem_univ i)).trans
      ((div_le_iff₀' bk).mp hl))
    refine ⟨⟨m, hm⟩, fun i => ?_⟩
    have h₁ : (x i:ℝ) ≤ n * (m i:ℝ) := (div_le_iff₀' bn).mp (Nat.le_ceil _)
    have h₂ : (n:ℝ) * (m i:ℝ) ≤ x i + (n:ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (show 0 ≤ (x i:ℝ)/n by positivity)).le bn.le)
      rw [mul_add, mul_div_cancel₀ _ bn.ne', mul_one]
    change _ ≤ n * m i ∧ _
    exact_mod_cast And.intro h₁ h₂

private theorem absorb {P r : ℝ} (hp : 0 ≤ P) (hr : 0 < r) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ x : D → ℕ, ∀ b n : ℕ,
      (n:ℝ) ≤ volume x / K + b →
      P * (n:ℝ)^2 ≤ r * energy x + 2 * P * (b:ℝ)^2 := by
  obtain ⟨K, hk⟩ := exists_nat_gt (max 1 (2*P*Fintype.card D / r))
  have h1 := (le_max_left _ _).trans hk.le
  have kb : 0 < (K:ℝ) := zero_lt_one.trans_le h1
  have two : 2 * P * Fintype.card D ≤ r * (K:ℝ)^2 :=
    (div_le_iff₀' hr).mp (((le_max_right _ _).trans hk.le).trans (by nlinarith))
  refine ⟨K, by exact_mod_cast h1, fun x b n hn => ?_⟩
  have h : 2*P*(volume x / K)^2 ≤ r * energy x := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2*P*(Fintype.card D * energy x) :=
        mul_le_mul_of_nonneg_left (volume_sq_le _) (by positivity)
      _ = (2*P*Fintype.card D) * energy x := by ring
      _ ≤ (r * K^2) * energy x := mul_le_mul_of_nonneg_right two (energy_nonneg _)
      _ = _ := by ring
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) hp)
  linarith [mul_nonneg hp (sq_nonneg (volume x / K - b))]

/-- Choose pattern size bound K so that, even if repetition must be rounded
to a multiple of arbitrary b, we can dominate each demand vector by a
repeated pattern with budget controlled up to an additive constant. -/
theorem patterns (D S : Type) [Fintype D] [Fintype S] {ρ : ℝ} (hr : 0 < ρ) :
    ∃ K : ℕ, ∀ b : ℕ, 0 < b → ∃ B : ℕ, ∀ x : D → ℕ, ∃ n,
      0 < n ∧ b ∣ n ∧ n ≤ (∑ i, x i) + b ∧
      ∃ m : Pattern D K, (∀ i, x i ≤ n * m.val i) ∧
        (n:ℝ)^2 * budget S ρ m.val ≤ 1.0004 * (ρ * energy x) + B := by
  let P := 1.0001 * (ρ * (Fintype.card D * 10001)) + Fintype.card S * 40004
  obtain ⟨K, hk, h⟩ := absorb (D := D) (show 0 ≤ P by unfold P; positivity)
    (show 0 < 0.0001 * ρ by positivity)
  refine ⟨K, fun b hb => ⟨⌈2 * P * (b:ℝ)^2⌉₊, fun x => ?_⟩⟩
  obtain ⟨n, hn, hd, hl, m, hm⟩ := grid hk hb x
  refine ⟨n, hn, hd, ?_, m, fun i => (hm i).1, ?_⟩
  · have hle := hl.trans (add_le_add (div_le_self (volume_nonneg _) (by exact_mod_cast hk))
      le_rfl)
    unfold volume at hle
    exact_mod_cast hle
  · have he : (n:ℝ)^2 * energy m.val ≤
        1.0001 * energy x + Fintype.card D * (10001 * (n:ℝ)^2) := by
      unfold energy
      rw [mul_sum, mul_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) (show (n:ℝ) * m.val i ≤ (x i:ℝ) + n by
        exact_mod_cast (hm i).2) 2).trans (young ..)
    calc
      _ ≤ (1.0001:ℝ)^2 * (ρ * energy x) + P * (n:ℝ)^2 := by
        unfold budget P
        linarith [mul_le_mul_of_nonneg_left he hr.le]
      _ ≤ _ := by
        linarith [h x b n hl, mul_nonneg hr.le (energy_nonneg x),
          Nat.le_ceil (2 * P * (b:ℝ)^2)]

end OAI.Geometry.Langlands.EF.Shrink.Estimate
