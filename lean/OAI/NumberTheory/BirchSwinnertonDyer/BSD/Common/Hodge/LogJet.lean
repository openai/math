module

public import Mathlib.Algebra.CharP.Algebra

/-!
# Truncated nilpotent logarithm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
  [RingHomClass F R S]

/-- Nonzero naturals are units in R. -/
def NatUnits (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ), n ≠ 0 → IsUnit (n : R)

lemma NatUnits.map (h : NatUnits R) (f : F) : NatUnits S :=
  fun n hn => (map_natCast f n) ▸ (h n hn).map f

lemma NatUnits.field (K : Type*) [Field K] [CharZero K] : NatUnits K :=
  fun _ hn => (Nat.cast_ne_zero.mpr hn).isUnit

lemma natUnits (K : Type*) [Field K] [CharZero K] [Algebra K R] : NatUnits R :=
  (NatUnits.field K).map (algebraMap K R)

open Finset

/-- Taylor series for log at 1, truncated after terms of degree < n.
Used when all nonzero naturals are units (e.g. ℚ_p-algebras). -/
def logJet (n : ℕ) (x : R) : R :=
  ∑ k ∈ range n, (-1) ^ (k+1) * Ring.inverse (k : R) * (x - 1) ^ k

lemma map_inverse (f : F) {x : R} (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  apply (hx.map f).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel _ hx, Ring.mul_inverse_cancel _ (hx.map f), map_one]

lemma map_inverse_natCast (h : NatUnits R) (f : F) (n : ℕ) :
    f (Ring.inverse (n : R)) = Ring.inverse (n : S) := by
  by_cases hn : n = 0
  · simp [hn, Ring.inverse_zero]
  rw [map_inverse f (h _ hn), map_natCast]

lemma map_logJet (h : NatUnits R) (f : F) (n : ℕ) (x : R) :
    f (logJet n x) = logJet n (f x) := by
  simp only [logJet, map_sum, map_mul, map_pow, map_neg, map_sub, map_one, map_inverse_natCast h]

@[simp] lemma logJet_zero (x : R) : logJet 0 x = 0 := by simp [logJet]

@[simp] lemma logJet_one (x : R) : logJet 1 x = 0 := by simp [logJet, Ring.inverse_zero]

lemma logJet_succ (n : ℕ) (x : R) :
    logJet (n+1) x = logJet n x + (-1) ^ (n+1) * Ring.inverse (n : R) * (x - 1) ^ n :=
  sum_range_succ _ _

lemma logJet_two (x : R) : logJet 2 x = x - 1 := by
  simp [logJet_succ, Ring.inverse_one, show (2:ℕ) = 1 + 1 from rfl]

@[simp] lemma logJet_one_right (n : ℕ) : logJet n (1:R) = 0 := by
  unfold logJet
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk, Ring.inverse_zero]
  simp [hk]

lemma dvd_logJet_sub {m n : ℕ} (h : m ≤ n) (x : R) :
    (x - 1)^m ∣ logJet n x - logJet m x := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [logJet_succ, add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _)

lemma logJet_eq {m n : ℕ} (h : m ≤ n) {x : R} (hx : (x - 1)^m = 0) :
    logJet n x = logJet m x := by
  simpa only [hx, zero_dvd_iff, sub_eq_zero] using dvd_logJet_sub h x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
