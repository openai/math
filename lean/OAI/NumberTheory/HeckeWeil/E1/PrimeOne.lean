module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# Degree-one unramified primes and bounded sets thereof
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil

/-- Field hypotheses in the reduced problem and joint realization (total
complexity is redundant). -/
class ReducedField (K : Type*) [Field K] : Prop extends NumberField.IsTotallyComplex K where
  sixth : ∃ x : K, IsPrimitiveRoot x 6
  sqrt2 : ∃ x : K, x ^ 2 = 2

variable (K : Type*) [Field K] [NumberField K]

/-- Local degree one. -/
abbrev PrimeOne.isOne {K : Type*} [Field K] (v : FinPlace K) := v.deg = 1

/-- Finite places with e=f=1. The condition is on this place, not necessarily
all places over the same rational prime. -/
abbrev PrimeOne := {v : FinPlace K // PrimeOne.isOne v}

namespace PrimeOne
variable {K} (v : PrimeOne K)

/-- The prime as a real number. -/
def p : ℝ := v.1.resPrime.val

omit [NumberField K] in
lemma deg : v.1.deg = 1 := v.property

omit [NumberField K] in
lemma e : v.1.e = 1 :=
  Nat.eq_one_of_dvd_one (by rw [← v.deg]; unfold FinPlace.deg; exact dvd_mul_right _ _)

omit [NumberField K] in
lemma f : v.1.f = 1 :=
  Nat.eq_one_of_dvd_one (by rw [← v.deg]; unfold FinPlace.deg; exact dvd_mul_left _ _)

lemma absNorm : v.1.asIdeal.absNorm = v.1.resPrime.val := by
  rw [v.1.absNorm_eq, v.f, pow_one]

lemma two_le_p : 2 ≤ v.p := by unfold p; exact_mod_cast v.1.resPrime.property.two_le

lemma one_lt_p : 1 < v.p := lt_of_lt_of_le (by norm_num) v.two_le_p

lemma p_pos : 0 < v.p := zero_lt_one.trans v.one_lt_p

lemma log_p_pos : 0 < Real.log v.p := Real.log_pos v.one_lt_p

variable (K)

/-- All such primes up to x inclusive. -/
def upto (x : ℝ) : Finset (PrimeOne K) :=
  (((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).biUnion (pPlaces K)).preimage
    Subtype.val Subtype.val_injective.injOn

variable {K} in
@[simp] lemma mem_upto {x : ℝ} : v ∈ upto K x ↔ v.p ≤ x := by
  simp [upto, v.1.resPrime.property, v.1.resPrime.property.pos, p,
    Nat.le_floor_iff' (Ne.symm v.1.resPrime.property.pos.ne)]

lemma card_upto (x : ℝ) :
    (upto K x).card ≤ Module.finrank ℚ K * ⌊x⌋₊ := by
  unfold upto
  rw [Finset.card_preimage]
  refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
  have hm := Finset.card_filter_le (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime
  rw [Nat.card_Ioc, Nat.sub_zero] at hm
  rw [Nat.mul_comm]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hm)
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  have : Fact p.Prime := ⟨(Finset.mem_filter.mp hp).2⟩
  exact card_pPlaces_le K p

lemma rcard_upto {x : ℝ} (hx : 0 ≤ x) :
    ((upto K x).card : ℝ) ≤ Module.finrank ℚ K * x :=
  le_trans (by exact_mod_cast card_upto K x)
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (Nat.cast_nonneg _))

end PrimeOne
end OAI.NumberTheory.HeckeWeil
