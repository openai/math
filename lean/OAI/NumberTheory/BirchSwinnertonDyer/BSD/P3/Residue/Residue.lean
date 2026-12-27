module

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Comparing residue constants

For two commuting ring maps `X Y : W(K) →+* R`, where K is algebraic
over a finite prime field, the projector where X[r] = Y[s] for residue
elements r,s. It is convenient not to need a characteristic assumption
on R for the finite partitions themselves. Thus we partition into all
power branches, rather than only Frobenius-conjugate ones. Support on
consistent Frobenius branches can then be established as needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue

open scoped TensorProduct
open WittVector
open Algebra.TensorProduct

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K]
variable {R : Type*} [Ring R]

open scoped Classical

section

variable {A B : Type*} [Ring A] [Ring B]

/-- Pairing the two actions, multiplicative when they commute. -/
def pair (X : A →+* R) (Y : B →+* R) : A ⊗[ℤ] B →ₗ[ℤ] R :=
  TensorProduct.lift ((LinearMap.mul ℤ R).compl₁₂
    X.toIntAlgHom.toLinearMap Y.toIntAlgHom.toLinearMap)

variable {X : A →+* R} {Y : B →+* R} (h : ∀ a b, Commute (X a) (Y b))

@[simp] lemma pair_tmul (X : A →+* R) (Y : B →+* R) (a b) :
    pair X Y (a ⊗ₜ b) = X a * Y b := rfl

@[simp] lemma pair_left (X : A →+* R) (Y : B →+* R) (a) :
    pair X Y (includeLeft (S := ℤ) a) = X a := by simp

@[simp] lemma pair_right (X : A →+* R) (Y : B →+* R) (b) :
    pair X Y (includeRight b) = Y b := by simp

@[simp] lemma pair_one (X : A →+* R) (Y : B →+* R) : pair X Y 1 = 1 := by
  change X 1 * Y 1 = 1
  simp

include h in
lemma pair_mul (a b) : pair X Y (a*b) = pair X Y a * pair X Y b := by
  let F := Algebra.TensorProduct.lift X.toIntAlgHom Y.toIntAlgHom h
  have e : ∀ z, pair X Y z = F z := by
    intro z
    induction z using _root_.TensorProduct.inductionOn with
    | tmul => rfl
    | add => simp_all only [map_add]
  simp only [e, map_mul]

end

variable (p)

local notation "W" => WittVector p K
local notation "τ" => teichmuller p
local notation "D" => W ⊗[ℤ] W

omit p in
def branches (r : K) : Finset K :=
  if r = 0 then {0} else (Finset.range (orderOf r)).image (r ^ ·)

abbrev L : W →ₐ[ℤ] D := includeLeft
abbrev T : W →ₐ[ℤ] D := includeRight

def factor (r s : K) (i : ℕ) : D := (L p (τ r) * T p (τ s⁻¹)) ^ i

def atom (r s : K) : D :=
  if s ∈ branches r then
    if r = 0 then 1 else
    T p (Ring.inverse (orderOf r : W)) *
      ∑ i ∈ Finset.range (orderOf r), factor p r s i
  else 0

variable {p} in
def eq (X Y : W →+* R) (r s : K) : R :=
  pair X Y (atom p r s)

variable {p} in
def tests (X Y : W →+* R) (S : Finset (K × K)) : R :=
  pair X Y (∏ z ∈ S, atom p z.1 z.2)

omit p in
lemma mem_branches {r s : K} (hr : r ≠ 0) :
    s ∈ branches r ↔ ∃ i < orderOf r, r ^ i = s := by
  simp [branches, hr]
lemma atom_zero {r s : K} (hs : s ∉ branches r) : atom p r s = 0 := by simp [atom, hs]

lemma atom_mul_left (r s : K) :
    atom p r s * L p (τ r) = atom p r s * T p (τ s) := by
  by_cases hs : s ∈ branches r; swap
  · simp [atom_zero p hs]
  by_cases hr : r = 0
  · subst r
    simp [branches] at hs
    simp [hs]
  obtain ⟨j, _, rfl⟩ := (mem_branches hr).mp hs
  set s := r ^ j
  set b : D := T p (τ s⁻¹)
  have inv : b * T p (τ s) = 1 := by
    dsimp only [b]
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hr), map_one, map_one]
  have one : (L p (τ r) * b) ^ orderOf r = 1 := by
    rw [mul_pow]
    dsimp only [b,s]
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one, one_mul,
      ← map_pow, ← map_pow, inv_pow, pow_right_comm, pow_orderOf_eq_one,
      one_pow, inv_one, map_one, map_one]
  have e : atom p r s * (L p (τ r) * b) = atom p r s := by
    rw [← sub_eq_zero, ← mul_sub_one, atom, _root_.ite_eq_left hs, _root_.ite_eq_right hr, mul_assoc]
    unfold factor
    rw [geom_sum_mul, one, sub_self, mul_zero]
  calc
    _ = atom p r s * (L p (τ r) * b) * T p (τ s) := by rw [mul_assoc, mul_assoc, inv, mul_one]
    _ = _ := by rw [e]

section Algebraic

variable [CharP K p]

lemma unit_sub {r s : K} (h : r ≠ s) : IsUnit (τ r - τ s) := by
  apply isUnit_of_coeff_zero_ne_zero
  change constantCoeff (τ r - τ s) ≠ 0
  rw [map_sub]
  exact sub_ne_zero.mpr h

variable [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]

open IntermediateField in
lemma order_props {r : K} (h : r ≠ 0) :
    0 < orderOf r ∧ IsUnit (orderOf r : W) := by
  let L := (ZMod p)⟮r⟯
  let a : L := ⟨r, mem_adjoin_simple_self _ _⟩
  have : FiniteDimensional (ZMod p) L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)
  have : Finite L := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite L
  have d : orderOf r ∣ Fintype.card L - 1 :=
    orderOf_dvd_of_pow_eq_one
      (congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one a (fun e => h (congrArg Subtype.val e))))
  refine ⟨Nat.pos_of_dvd_of_pos d (Nat.sub_pos_of_lt Fintype.one_lt_card), ?_⟩
  apply isUnit_of_coeff_zero_ne_zero
  change constantCoeff (orderOf r : W) ≠ 0
  rw [map_natCast]
  have n : (Fintype.card L : K) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg L.val (FiniteField.cast_card_eq_zero L)
  intro e
  have hz : (((Fintype.card L - 1 : ℕ) : K)) = 0 :=
    zero_dvd_iff.mp (e ▸ Nat.cast_dvd_cast d)
  rw [Nat.cast_sub Fintype.one_lt_card.le, n, Nat.cast_one, sub_eq_zero] at hz
  exact zero_ne_one hz

lemma sum_atom (r : K) : (∑ s ∈ branches r, atom p r s) = 1 := by
  by_cases hr : r = 0
  · subst r
    simp [branches, atom]
  obtain ⟨ho,hu⟩ := order_props p hr
  have hf (i : ℕ) (hi : i < orderOf r) (hne : i ≠ 0) :
      (∑ j ∈ Finset.range (orderOf r), factor p r (r^j) i) = 0 := by
    let b : D := T p (τ (r^i)⁻¹)
    have e : b ^ orderOf r = 1 := by
      unfold b
      rw [← map_pow, ← map_pow, inv_pow, pow_right_comm, pow_orderOf_eq_one, one_pow,
        inv_one, map_one, map_one]
    have u : IsUnit (b - 1) := by
      have ne : (r^i)⁻¹ ≠ 1 := fun h =>
        hne (pow_injOn_Iio_orderOf hi ho (by simpa using h))
      simpa only [map_one,map_sub] using (unit_sub p ne).map (T p)
    have eqn (j : ℕ) : factor p r (r^j) i = L p (τ r)^i * b^j := by
      unfold factor b
      rw [mul_pow]
      simp only [← map_pow, inv_pow]
      rw [pow_right_comm r j i]
    simp_rw [eqn]
    rw [← Finset.mul_sum, show (∑ j ∈ Finset.range (orderOf r), b ^ j) = 0 from
      u.mul_right_cancel (by rw [geom_sum_mul, e, sub_self, zero_mul])]
    exact mul_zero _

  calc
    _ = ∑ s ∈ branches r, T p (Ring.inverse (orderOf r : W)) *
        ∑ i ∈ Finset.range (orderOf r), factor p r s i :=
      Finset.sum_congr rfl fun s hs => by rw [atom, _root_.ite_eq_left hs, _root_.ite_eq_right hr]
    _ = 1 := by
      rw [← Finset.mul_sum, branches, _root_.ite_eq_right hr, Finset.sum_image (by
        simpa using (pow_injOn_Iio_orderOf (x := r))), Finset.sum_comm]
      rw [Finset.sum_eq_single_of_mem (0:ℕ) (Finset.mem_range.mpr ho)
        (fun i hi hi' => hf i (Finset.mem_range.mp hi) hi')]
      simp only [factor, pow_zero, Finset.sum_const, Finset.card_range, nsmul_one]
      rw [← map_natCast (T p), ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]

end Algebraic

section
variable {p}
variable {X Y : WittVector p K →+* R} (h : ∀ a b, Commute (X a) (Y b))

include h

lemma eq_mul (r s : K) : eq X Y r s * X (τ r) = eq X Y r s * Y (τ s) := by
  unfold eq
  rw [← pair_left X Y, ← pair_right X Y, ← pair_mul h, ← pair_mul h]
  exact congrArg (pair X Y) (atom_mul_left p r s)

lemma mul_eq (r s : K) : X (τ r) * eq X Y r s = Y (τ s) * eq X Y r s := by
  unfold eq
  rw [← pair_left X Y, ← pair_right X Y, ← pair_mul h, ← pair_mul h]
  congr 1
  rw [mul_comm, atom_mul_left, mul_comm]

lemma tests_mul {S : Finset (K × K)} {r s : K} (hm : (r,s) ∈ S) :
    tests X Y S * X (τ r) = tests X Y S * Y (τ s) := by
  unfold tests
  rw [← pair_left X Y, ← pair_right X Y, ← pair_mul h, ← pair_mul h]
  congr 1
  rw [← Finset.prod_erase_mul _ _ hm, mul_assoc, mul_assoc, atom_mul_left]

lemma tests_cons {S : Finset (K × K)} {r s : K} (hm : (r,s) ∉ S) :
    tests X Y (S.cons (r,s) hm) = eq X Y r s * tests X Y S := by
  unfold eq tests
  rw [Finset.prod_cons, pair_mul h]

lemma tests_mul_comm (S : Finset (K × K)) (z : D) :
    Commute (tests X Y S) (pair X Y z) := by
  unfold Commute SemiconjBy tests
  rw [← pair_mul h, mul_comm, pair_mul h]

omit h

lemma eq_zero (X Y : W →+* R) {r s : K} (hs : s ∉ branches r) : eq X Y r s = 0 := by
  rw [eq, atom_zero p hs, map_zero]

@[simp] lemma tests_empty (X Y : W →+* R) : tests X Y ∅ = 1 := by simp [tests]

variable [CharP K p] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]

lemma sum_eq (X Y : W →+* R) (r : K) : (∑ s ∈ branches r, eq X Y r s) = 1 := by
  unfold eq
  rw [← map_sum, sum_atom, pair_one]

include h

/-- Criterion projecting onto the branch (on right ideals). -/
lemma eq_mul_iff (r s : K) (z : R) :
    eq X Y r s * z = z ↔ X (τ r) * z = Y (τ s) * z := by
  constructor
  · intro e
    rw [← e, ← mul_assoc, mul_eq h, mul_assoc]
  intro e
  have van (t : K) (hne : t ≠ s) : eq X Y r t * z = 0 := by
    have u := (unit_sub p hne).map Y
    apply u.mul_left_cancel
    rw [mul_zero, map_sub, sub_mul, ← mul_assoc, ← mul_eq h, mul_assoc, sub_eq_zero]
    have c (z : D) : Commute (eq X Y r t) (pair X Y z) := by
      unfold Commute SemiconjBy eq
      rw [← pair_mul h, mul_comm, pair_mul h]
    rw [← pair_left X Y, ← pair_right X Y, ← (c _).left_comm, ← (c _).left_comm, pair_left, pair_right, e]
  calc
    _ = ∑ t ∈ branches r, eq X Y r t * z := by
      symm
      exact Finset.sum_eq_single _ (fun _ _ => van _) (fun hs => by rw [eq_zero X Y hs, zero_mul])
    _ = z := by rw [← Finset.sum_mul, sum_eq, one_mul]

lemma tests_mul_iff (S : Finset (K × K)) (z : R) :
    tests X Y S * z = z ↔ ∀ r s, (r,s) ∈ S → X (τ r) * z = Y (τ s) * z := by
  constructor
  · intro e r s hm
    have c (t : D) := tests_mul_comm h S t
    rw [← e, ← mul_assoc, ← mul_assoc, ← pair_left X Y, ← pair_right X Y,
      ← (c _).eq, ← (c _).eq, pair_left, pair_right, tests_mul h hm]
  induction S using Finset.cons_induction with
  | empty => simp
  | cons rs S hm ih =>
    rcases rs with ⟨r,s⟩
    intro hs
    rw [tests_cons h hm, mul_assoc, ih (fun r s h => hs r s (by simp [h]))]
    exact (eq_mul_iff h r s z).mpr (hs _ _ (by simp))

lemma eq_idem (r s : K) : IsIdempotentElem (eq X Y r s) :=
  (eq_mul_iff h r s _).mpr (mul_eq h r s)

lemma tests_idem (S : Finset (K × K)) : IsIdempotentElem (tests X Y S) := by
  apply (tests_mul_iff h S _).mpr
  intro r s hm
  rw [← pair_left X Y, ← pair_right X Y,
    ← (tests_mul_comm h S _).eq, ← (tests_mul_comm h S _).eq, pair_left, pair_right, tests_mul h hm]

end
variable {p}

lemma pair_map (X Y : W →+* R) {R' : Type*} [Ring R'] (f : R →+* R') (z : D) :
    f (pair X Y z) = pair (f.comp X) (f.comp Y) z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]

lemma commute_pair (X Y : W →+* R) {t : R} (hx : ∀ a, Commute t (X a)) (hy : ∀ a, Commute t (Y a))
    (z : D) : Commute t (pair X Y z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => exact (hx a).mul_right (hy b)
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

variable {R' : Type*} [Ring R']

lemma relation_pair (X Y : W →+* R) (X' Y' : W →+* R')
    (P : R → R' → Prop) :
    (zero : P 0 0) →
    (add : ∀ {a b c d}, P a b → P c d → P (a+c) (b+d)) →
    (mul : ∀ {a b c d}, P a b → P c d → P (a*c) (b*d)) →
    (hx : ∀ a, P (X a) (X' a)) →
    (hy : ∀ a, P (Y a) (Y' a)) →
    (z : D) → P (pair X Y z) (pair X' Y' z) := fun _ add mul hx hy z => by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a b => exact mul (hx a) (hy b)
  | add a b ha hb => rw [map_add,map_add]; exact add ha hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue
