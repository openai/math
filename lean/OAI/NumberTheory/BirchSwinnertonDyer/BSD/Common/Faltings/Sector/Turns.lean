module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sector
public import Mathlib.FieldTheory.Finite.Trace

public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Digit sums on a field quotient

Writing N = p^D - 1, the successive powers of Frobenius give
exponents b_i = p^i a mod N. Write c_i for the carry
(p b_i - b_{i+1})/N. Thus c_i are the digits.
Tallying carries over one period (degree m of the field) gives a weight.
Here we record identities to establish

* a sharp power of p coming from normalized translations;
* determinant on this quotient = cyclotomic to that weight;
* if weight ≤ m, then each eigenweight has base-p digit sum ≤ D.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sector

open BSD.Modular Finset
open scoped LocalNorm

variable {p : Nat.Primes} {L : Radical p} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {ρ : Iq p →* Module.End (ZMod p) V} {F : Type} [Field F] [Algebra (ZMod p) F]
  (S : Sector L ρ F)

local notation "m" => Module.finrank (ZMod p) F

def turn (i : ℕ) := S.a * p.val ^ i % L.N
def carry (i : ℕ) := (S.turn i * p.val) / L.N
def weight := ∑ i ∈ range m, S.carry i

lemma turn_lt (i : ℕ) : S.turn i < L.N := Nat.mod_lt _ L.N_pos

lemma turn_succ (i : ℕ) :
    S.turn (i + 1) + L.N * S.carry i = S.turn i * p.val := by
  have : S.turn (i + 1) = S.turn i * p.val % L.N := by
    rw [turn, turn, Nat.mod_mul_mod, pow_succ, mul_assoc]
  rw [this, carry, Nat.mod_add_div]

lemma ω_turn (σ : Iq p) (i : ℕ) :
    L.ω σ ^ S.turn i = S.ι (S.u σ).val ^ (p.val ^ i) := by
  rw [S.fit, ← pow_mul, turn, ← pow_eq_pow_mod _ (L.ω_pow σ)]

lemma turn_sum_aux (n : ℕ) :
    (p.val - 1) * ∑ i ∈ range n, S.turn i + S.turn 0 =
    L.N * ∑ i ∈ range n, S.carry i + S.turn n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, mul_add, add_right_comm, ih, add_assoc]
    rw [← one_add_mul, Nat.add_sub_of_le (show 1 ≤ _ from p.prop.pos), mul_comm p.val, ← S.turn_succ]
    ac_rfl

variable [Fintype F]

lemma card : Fintype.card F = p.val ^ m := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

lemma turn_period : Function.Periodic S.turn m := by
  intro i
  apply L.primitive.pow_inj (S.turn_lt _) (S.turn_lt _)
  rw [ω_turn, ω_turn, pow_add, mul_comm, pow_mul, ← map_pow, ← card, FiniteField.pow_card]

lemma turn_sum :
    (p.val - 1) * ∑ i ∈ range m, S.turn i = L.N * S.weight :=
  add_right_cancel ((S.turn_sum_aux m).trans (congrArg (_ + ·) (by simpa using S.turn_period 0)))

lemma turn_prod :
    ∏ i ∈ range m, (L.π ^ S.turn i) ^ (p.val - 1) = (p.val : K p) ^ S.weight := by
  rw [Finset.prod_pow, prod_pow_eq_pow_sum, ← pow_mul, mul_comm, turn_sum, pow_mul, L.rad']

lemma det (σ : Iq p) :
    (Algebra.lmul (ZMod p) F (S.u σ).val).det = (cycMod ℚ_[p] p σ.val).val ^ S.weight := by
  have he : (∑ i ∈ range m, S.turn i) = (L.N / (p.val - 1)) * S.weight := by
    apply mul_left_cancel₀ (Nat.sub_ne_zero_of_lt p.prop.one_lt)
    rw [turn_sum, ← mul_assoc, Nat.mul_div_cancel' L.div]
  apply (algebraMap _ (k p)).injective
  rw [map_pow, ← L.ω_cyclo, ← pow_mul, ← he, ← Algebra.norm_apply,
    ← S.ι.commutes, FiniteField.algebraMap_norm_eq_prod_pow, map_prod]
  simp_rw [Nat.card_zmod, map_pow, ← S.ω_turn]
  exact prod_pow_eq_pow_sum _ _ _

omit [Fintype F] in
private lemma digits_aux (n : ℕ) :
    ∃ b : Multiset ℕ, b.card = (∑ i ∈ range n, S.carry i) ∧
      S.turn 0 * p.val ^ n = S.turn n + L.N * (b.map (p.val ^ ·)).sum := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, e⟩ := ih
    refine ⟨b.map (· + 1) + Multiset.replicate (S.carry n) 0, by simp [hb, sum_range_succ], ?_⟩
    rw [pow_succ, ← mul_assoc, e, add_mul, ← S.turn_succ]
    simp [pow_succ, Multiset.sum_map_mul_right]
    ring

lemma digits (hw : S.weight ≤ m) :
    ∃ b : Multiset ℕ, b.card ≤ L.D ∧ S.turn 0 = (b.map (p.val ^ ·)).sum := by
  have per i j : S.turn (m * j + i) = S.turn i := by
    simpa [smul_eq_mul, mul_comm j, add_comm i] using S.turn_period.nsmul j i
  have ct j : (∑ i ∈ range (m * j), S.carry i) ≤ m * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, sum_range_add]
      apply Nat.add_le_add ih
      simpa [carry, per, weight] using hw
  obtain ⟨j, hj⟩ := S.div
  obtain ⟨b, hb, e⟩ := S.digits_aux L.D
  refine ⟨b, by rw [hb, hj]; exact ct j, mul_left_cancel₀ L.N_pos.ne' ?_⟩
  have : p.val ^ L.D = 1 + L.N := (Nat.add_sub_of_le (Nat.one_le_pow _ _ p.prop.pos)).symm
  have e' : S.turn L.D = S.turn 0 := by rw [hj]; exact per 0 j
  rw [this, mul_add, mul_one, e', mul_comm] at e
  exact add_left_cancel e

open Polynomial

/-- Norm polynomial in terms of conjugates. Large characteristic for
convenience: compare evaluations in the prime field. -/
private lemma polynomial (hp : m < p.val) (x : F) :
    (Algebra.lmul (ZMod p) F x).charpoly.map (algebraMap _ (k p)) =
      ∏ i ∈ range m, (X - C (S.ι x ^ (p.val ^ i))) := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (algebraMap (ZMod p) (k p)).injective
  · intro y
    rw [eval_map_apply, eval_prod, LinearMap.eval_charpoly,
      ← (Algebra.lmul (ZMod p) F).commutes, ← map_sub, ← Algebra.norm_apply,
      ← S.ι.commutes, FiniteField.algebraMap_norm_eq_prod_pow, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.card_zmod, map_pow, map_sub, S.ι.commutes, sub_pow_char_pow, ← map_pow,
      eval_sub, eval_X, eval_C, ZMod.pow_card_pow]
  · rw [natDegree_finsetProd_X_sub_C_eq_card]
    simp [LinearMap.charpoly_natDegree, hp]

lemma roots (hw : S.weight ≤ m) (hp : m < p.val) (σ : Iq p)
    (x : k p)
    (hx : ((Algebra.lmul (ZMod p) F (S.u σ).val).charpoly.map (algebraMap _ _)).IsRoot x) :
    ∃ b : Multiset ℕ, b.card ≤ L.D ∧ x = (b.map (fun i => L.ω σ ^ (p.val ^ i))).prod := by
  rw [S.polynomial hp, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨j, -, hj⟩ := hx
  have e := S.ω_turn σ 0
  rw [pow_zero, pow_one] at e
  rw [eval_sub, eval_X, eval_C, sub_eq_zero, ← e] at hj
  obtain ⟨b, hb, h⟩ := S.digits hw
  refine ⟨b.map (· + j), by simpa using hb, ?_⟩
  rw [hj, h]
  clear h hb
  induction b using Multiset.induction with
  | empty => simp
  | cons i b ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, pow_add, mul_pow, ih,
      Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, pow_add, pow_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Sector
