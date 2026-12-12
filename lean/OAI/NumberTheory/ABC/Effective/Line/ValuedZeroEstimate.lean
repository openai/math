module

public import OAI.NumberTheory.ABC.Effective.Line.ValuationBounds
public import OAI.NumberTheory.ABC.Effective.Line.FrobeniusEstimate
import OAI.NumberTheory.ABC.Effective.Line.ValuationInduction
import OAI.NumberTheory.ABC.Witt.WeightsBasic

namespace OAI.NumberTheory.ABC.Effective.Line.Valued
open ABC.Witt ABC.Zero OAI.RingTheory

variable {σ K : Type} [Fintype σ] [Field K]
variable {s p : ℕ} [NeZero s] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {M : ℕ} {g : Data σ s M p K Γ} {j k : Fin s}

attribute [local instance] Data.faithful
local notation "v" => g.μ s
local notation "v⁺" => g.μ j.val

variable (g j) in
/-- The desired bound at one level, for a given degree parameter. -/
def Bound (L : ℕ) : Prop :=
  ∀ ⦃f⦄, f ≠ 0 → Deg (wt p) (L * (p : ℝ) ^ j.val) f →
    max 0 (v⁺ f) ≤ v f + (p ^ j.val) • g.t

variable {f : WP σ s K}
local notation "r" => Fintype.card σ
local notation "A" => 1 + r * (2 + M)

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem scale_bot {n : ℕ} (hn : n ≠ 0) : n • (⊥ : WithBot Γ) = ⊥ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [succ_nsmul, WithBot.add_bot]

theorem cancel {a b : WithBot Γ} {n : ℕ} (hn : n ≠ 0) :
    n • a ≤ n • b → a ≤ b := by
  cases a with
  | bot => exact fun _ => bot_le
  | coe a =>
    rw [← WithBot.coe_nsmul]
    cases b with
    | bot =>
      rw [scale_bot hn]
      intro h
      exact (WithBot.coe_ne_bot (bot_unique h)).elim
    | coe b => rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, WithBot.coe_le_coe,
        nsmul_le_nsmul_iff_right hn]; exact id

theorem scale_max (x : WithBot Γ) (n : ℕ) :
    n • max 0 x = max 0 (n • x) := by
  have mono : Monotone (fun y : WithBot Γ => n • y) := fun _ _ h => nsmul_le_nsmul_right h _
  simpa using mono.map_max (a := 0) (b := x)

local notation "P" => p ^ k.val

/-- One application of Frobenius extraction preserves both estimates,
with tolerance loss `A`. -/
theorem extract (root : Root.Compare) {L : ℕ} (hj : k.val = j.val + 1)
    (ih : Bound g j L) (h : Lower p k f)
    (hd : Deg (wt p) (L * (p : ℝ) ^ k.val) f) (hn : f ≠ 0) :
    max 0 (v⁺ f) ≤ v f + (A * P) • g.t := by
  have tangent (i l x) : v (D p i l x) ≤ v x + p ^ l.val • (M • g.t) := by
    rw [← mul_smul, mul_comm]
    exact g.tangent i l x
  rw [hj, pow_succ', mul_left_comm] at hd
  obtain ⟨x, hx, hplus, hord⟩ := root k v⁺ v g.nonneg (nsmul_nonneg g.nonneg M)
    (g.slot _) (g.slot _) tangent h hd
  have hne : x ≠ 0 := by
    intro hz
    rw [hz, v⁺.map_zero, scale_bot (Fact.out (p := p.Prime)).ne_zero, WithBot.bot_add] at hplus
    exact v⁺.ne_bot hn (bot_unique hplus)
  have step : p • max 0 (v⁺ x) ≤ p • v x + P • g.t := by
    rw [hj, pow_succ', mul_smul, ← smul_add]
    exact nsmul_le_nsmul_right (ih hne hx) _
  calc
    _ ≤ p • max 0 (v⁺ x) + (r * P) • g.t :=
      max_le (add_nonneg (nsmul_nonneg (le_max_left ..) _) (nsmul_nonneg g.nonneg _))
        (hplus.trans (add_le_add (nsmul_le_nsmul_right (le_max_right ..) p) le_rfl))
    _ ≤ v f + (r * P) • (g.t + M • g.t) + P • g.t + (r * P) • g.t :=
      add_le_add (step.trans (add_le_add hord le_rfl)) le_rfl
    _ = _ := by
      rw [smul_add, ← mul_smul, ← add_smul]
      simp only [add_assoc, ← add_smul]
      ring_nf

/-- Amplify before extraction. This reduces the tolerance needed at
scale `P`, without asking for a smaller tolerance at the previous level. -/
theorem amplify (root : Root.Compare) {L H C : ℕ} (hj : k.val = j.val + 1)
    (hpos : H ≠ 0) (hcost : M * p ^ j.val ≤ C) (hampl : A * P ≤ H * C)
    (ih : Bound g j (H * L)) :
    Stable g j k (L * (p : ℝ) ^ k.val) (C • g.t) := by
  refine ⟨nsmul_le_nsmul_left g.nonneg hcost, ?_⟩
  intro x h hd hn
  have hl : Lower p k (x ^ H) := fun i => by
    rw [Derivation.leibniz_pow, h]
    simp
  apply cancel hpos
  rw [scale_max, smul_add, ← v⁺.map_pow, ← (v).map_pow, ← mul_smul]
  exact (extract root hj ih hl (by rw [Nat.cast_mul, mul_assoc]; exact hd.pow H)
    (pow_ne_zero H hn)).trans (add_le_add le_rfl (nsmul_le_nsmul_left g.nonneg hampl))

variable {L : ℕ}
local notation "N" => Finset.card (words σ L)
local notation "B" => L * N + 1

/-- A level jump. `B` is the number of error units allowed in the
upper-level argument. Use `P / B` as one error unit there, and
amplify by `A * 2 * B` here (a factor independent of `p`). -/
theorem Bound.step (root : Root.Compare) (hj : k.val = j.val + 1)
    (hL : L < p) (hp : (M + 1) * B ≤ p)
    (ih : Bound g j ((A * 2 * B) * (2 ^ N * L))) :
    Bound g k L := by
  have hB : 0 < B := by omega
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).pos
  have hc : (M + 1) * p ^ j.val ≤ P / B := by
    rw [Nat.le_div_iff_mul_le hB, mul_right_comm, hj, pow_succ']
    exact Nat.mul_le_mul_right _ hp
  have hbig : 1 ≤ P / B := le_trans (Nat.mul_pos (Nat.zero_lt_succ M) (pow_pos hp1 _)) hc
  have hround : P ≤ 2 * (B * (P / B)) := by
    have hb := Nat.mul_le_mul_left B hbig
    have := Nat.mod_add_div P B
    have := Nat.mod_lt P hB
    omega
  have hcost : M * p ^ j.val ≤ P / B :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ M)) hc
  have hampl : A * P ≤ A * 2 * B * (P / B) := by
    rw [mul_assoc (A * 2), mul_assoc]
    exact Nat.mul_le_mul_left _ hround
  have st := amplify root hj (by positivity) hcost hampl ih
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] at st
  intro x hn hd
  apply (st.advance hj hL hn hd).trans
  rw [← mul_smul]
  exact add_le_add le_rfl (nsmul_le_nsmul_left g.nonneg (Nat.mul_div_le _ _))

open Filter

/-- The valued estimate, given Frobenius extraction with comparison. -/
public theorem estimate (root : Root.Compare) : Estimate := by
  intro τ _ s _ m l k
  induction k using WellFoundedLT.induction generalizing l with
  | ind k ih =>
    by_cases hz : k.val = 0
    · filter_upwards [eventually_gt_atTop l] with p hp
      intro _ K _ _ _ Γ _ _ _ g f hn hd
      rw [hz, pow_zero, mul_one] at hd
      obtain ⟨ha, hb⟩ := g.base hp hn hd
      rw [hz]
      exact (max_le le_rfl hb).trans (add_nonneg ha (nsmul_nonneg g.nonneg _))
    · let j : Fin s := ⟨k.val - 1, by omega⟩
      have hj : k.val = j.val + 1 := by dsimp [j]; omega
      let a := 1 + Fintype.card τ * (2 + m)
      let n := (words τ l).card
      let b := l * n + 1
      filter_upwards [eventually_gt_atTop l, eventually_ge_atTop ((m + 1) * b),
        ih j (by omega) (a * 2 * b * (2 ^ n * l))] with p hl hp h
      intro _ K _ _ _ Γ _ _ _ g f hn hd
      exact Bound.step root hj hl hp (fun {_} => h g) hn hd

end OAI.NumberTheory.ABC.Effective.Line.Valued
