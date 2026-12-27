module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Descent.Valuation
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Squarefree

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Nat (Primes)
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Two

structure Pattern (d : ℕ) (S : Finset Primes) : Prop where
  sf : Squarefree d
  eqn : d = 2 * ∏ p ∈ S, p.val
  one : ∀ p ∈ S, p.val % 8 = 1
  cross : ∀ p ∈ S, ∀ q ∈ S, IsSquare (q.val : ZMod p)

def p17 : Primes := ⟨17, by decide⟩
def p137 : Primes := ⟨137, by decide⟩

lemma shape_e : Pattern 34 {p17} := by
  refine ⟨by decide +kernel, ?_,?_,?_⟩
  · rw [Finset.prod_singleton]; rfl
  · simp [p17]
  · simp

lemma shape_t : Pattern 4658 {p17,p137} := by
  refine ⟨?_, ?_,?_,?_⟩
  · rw [show 4658=34*137 by decide, Nat.squarefree_mul (by decide)]
    exact ⟨shape_e.sf, p137.prop.squarefree⟩
  · rw [Finset.prod_insert (by decide),Finset.prod_singleton]; rfl
  · simp [p17,p137]
  · simp
    exact ⟨⟨1, by decide⟩,⟨47, by decide⟩⟩

lemma prime_dvd {p q : Primes} : p.val ∣ q.val ↔ p = q := by
  rw [q.prop.dvd_iff_eq p.prop.ne_one,eq_comm]
  exact Subtype.ext_iff.symm

namespace Pattern

variable {d : ℕ} {S : Finset Primes} (s : Pattern d S)

include s

lemma odd {p : Primes} (h : p ∈ S) : p.val ≠ 2 := by have := s.one p h; omega

lemma bad (p : Primes) : p.val ∣ d ↔ p.val = 2 ∨ p ∈ S := by
  rw [s.eqn, p.prop.dvd_mul, Nat.prime_two.dvd_iff_eq p.prop.ne_one, p.prop.prime.dvd_finsetProd_iff]
  rw [eq_comm]
  simp [prime_dvd]

lemma residue : (d : ZMod 8) = 2 := by
  have pr : ∀ p ∈ S, (p.val : ZMod 8) = 1 := by
    intro p hp
    rw [← ZMod.natCast_mod, s.one p hp,Nat.cast_one]
  rw [s.eqn,Nat.cast_mul,Nat.cast_prod,Finset.prod_eq_one pr,mul_one,Nat.cast_ofNat]

end Pattern

open PadicInt in
lemma square_dyad (x : ℤ) (hx : (x : ZMod 8) = 1) : IsSquare (x : ℚ_[2]) := by
  -- The congruence gives ‖1 - x‖ ≤ 1/8 in ℚ₂, so `Descent.sc_close` applies.
  have h := (norm_le_pow_iff_mem_span_pow (1-(x:ℤ_[2])) 3).mpr (by
    rw [← ker_toZModPow, RingHom.mem_ker,map_sub,map_one,map_intCast,sub_eq_zero]
    exact hx.symm)
  rw [PadicInt.norm_def,coe_sub,coe_one,coe_intCast] at h
  have two : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := by simpa using Padic.norm_p (p:=2)
  rw [← sc_eq_zero, ← sc_one, eq_comm]
  exact Descent.sc_close (h.trans_lt (by rw [norm_one,two]; norm_num))

private lemma obstruction (x : ℤ) (h : sc (x : ℚ_[2]) = 0) :
    IsSquare (x : ZMod 8) := by
  obtain ⟨a,e⟩ := (sc_eq_zero _).mp h
  have b : ‖a‖ ≤ 1 := by
    have v := (x : ℤ_[2]).property
    change ‖((x : ℤ_[2]) : ℚ_[2])‖ ≤ 1 at v
    rw [PadicInt.coe_intCast,e,norm_mul] at v
    nlinarith
  have sq : IsSquare (x : ℤ_[2]) := ⟨⟨a,b⟩, Subtype.ext ((PadicInt.coe_intCast _).trans e)⟩
  have := sq.map (PadicInt.toZModPow 3)
  rw [map_intCast] at this
  exact this

lemma independent {a : ℤ} (ha : a ∣ 2) :
    (sc (a : ℚ_[2]) = 0 → a = 1) ∧ sc (a : ℚ_[2]) ≠ sc 5 := by
  have small : a.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr ha
  have cases : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by
    have := (Nat.dvd_prime Nat.prime_two).mp small; omega
  constructor
  · intro h
    replace h := obstruction a h
    rw [isSquare_iff_exists_sq] at h
    revert h
    rcases cases with rfl|rfl|rfl|rfl <;> decide
  · intro h
    have nz : a ≠ 0 := by omega
    have sq := obstruction (a*5) (by
      rw [Int.cast_mul,Int.cast_ofNat,sc_mul (by exact_mod_cast nz) (by norm_num),h, Sq.add_self])
    rw [isSquare_iff_exists_sq] at sq
    revert sq
    rcases cases with rfl|rfl|rfl|rfl <;> decide

variable {d : ℕ} {S : Finset Primes} (s : Pattern d S)
include s

lemma Pattern.zero {p : Primes} (h : p ∈ S) : sc (p.val : ℚ_[2]) = 0 := by
  rw [sc_eq_zero]
  simpa using square_dyad p.val (by rw [Int.cast_natCast,← ZMod.natCast_mod,s.one _ h,Nat.cast_one])

lemma Pattern.five : IsSquare ((5 : ℚ_[2])^3 - (d : ℚ_[2])^2*5) := by
  convert square_dyad (5^3 - (d:ℤ)^2*5) (by push_cast; rw [s.residue]; decide) using 1
  push_cast
  rfl

omit s in
lemma sc_product (S : Finset Primes) {K : Type} [Field K] [CharZero K] :
    sc ((∏ p ∈ S,p.val : ℕ) : K) = ∑ p ∈ S, sc (p.val : K) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h,Nat.cast_mul, sc_mul, ih]
    · exact_mod_cast p.prop.ne_zero
    · exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun q _ => q.prop.ne_zero))

lemma Pattern.at_two : sc (d : ℚ_[2]) = sc 2 := by
  rw [s.eqn,Nat.cast_mul,Nat.cast_ofNat,sc_mul (by norm_num),sc_product,
    Finset.sum_eq_zero (fun _ h => s.zero h),add_zero]
  exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun q _ => q.prop.ne_zero))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
