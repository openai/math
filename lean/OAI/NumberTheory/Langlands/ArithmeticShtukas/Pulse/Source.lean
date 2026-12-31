module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.Digit.Period
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Prime supply used in Pulse

Only need a lower estimate for log-mass on intervals, with additive error
tending to zero at infinity (standard Chebotarev).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Digit Finset Filter

def gold (p : Nat.Primes) : ℝ := logP p.val * Real.exp (-logP p.val)

lemma gold_pos (p : Nat.Primes) : 0 < gold p :=
  mul_pos (logP_pos _) (Real.exp_pos _)

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]

local notation "d" => (Fintype.card Gal(E/ℚ) : ℝ)

open Classical in
def share (g : Gal(E/ℚ)) (p : Nat.Primes) : ℝ :=
  (∑ v : AbovePrime E p, if v.val.arFrob ℚ = g then (1 : ℝ) else 0) /
    Fintype.card (AbovePrime E p)

lemma share_nonneg (g : Gal(E/ℚ)) (p : Nat.Primes) : 0 ≤ share E g p := by
  unfold share
  positivity

lemma sum_share (f : Gal(E/ℚ) → ℝ) (p : Nat.Primes) :
    ∑ g, f g * share E g p =
      (∑ v : AbovePrime E p, f (v.val.arFrob ℚ)) / Fintype.card (AbovePrime E p) := by
  classical
  simp only [share, ← mul_div_assoc, ← sum_div, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  simp

class Source : Prop where
  late {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ a b : ℝ, C ≤ a →
      ∃ ps : Finset Nat.Primes,
        (∀ p ∈ ps, P p ∧ logP p.val ∈ Set.Ioo a b) ∧
        ∀ g : Gal(E/ℚ), (b - a - ε) / d ≤ ∑ p ∈ ps, gold p * share E g p

variable [Source E]

lemma Source.always {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) :
    ∃ C ≥ (1 : ℝ), ∀ a b : ℝ, 0 ≤ a →
      ∃ ps : Finset Nat.Primes,
        (∀ p ∈ ps, P p ∧ logP p.val ∈ Set.Ioo a b) ∧
        ∀ g : Gal(E/ℚ), (b - a - C) / d ≤ ∑ p ∈ ps, gold p * share E g p := by
  obtain ⟨c,hc,h⟩ := Source.late (E := E) hP 1 zero_lt_one
  refine ⟨c+1, by linarith, fun a b ha => ?_⟩
  obtain ⟨ps,hps,cost⟩ := h (a+c) b (by linarith)
  refine ⟨ps, fun p hp => ?_, fun g => by convert cost g using 1; ring⟩
  obtain ⟨h1,h2,h3⟩ := hps p hp
  exact ⟨h1, by linarith,h3⟩

lemma Source.any {P : Nat.Primes → Prop} (hP : ∀ᶠ p in cofinite, P p) (g : Gal(E/ℚ)) :
    ∃ (p : Nat.Primes) (v : AbovePrime E p), P p ∧ v.val.arFrob ℚ = g := by
  obtain ⟨C,_,h⟩ := Source.always E hP
  obtain ⟨ps,hps,cost⟩ := h 0 (C+1) le_rfl
  specialize cost g
  rw [sub_zero, add_sub_cancel_left] at cost
  by_contra! n
  rw [sum_eq_zero] at cost
  · exact not_lt_of_ge cost (by positivity)
  intro p hp
  simp [share, fun v => n p v (hps p hp).1]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
