module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal.Shoal
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Specialization at primitive roots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal
open Polynomial

variable {p : Nat.Primes} {m n : ℕ}

variable {z : PadicAlgCl p} {f g : RingOf p}

/-- Size at `z`, multiplicative (normalized to report indices). -/
def size (n : ℕ) (z : PadicAlgCl p) (f : RingOf p) : ℝ :=
  ‖aeval z f‖ ^ n.totient

theorem size_mul : size n z (f * g) = size n z f * size n z g := by
  simp [size, mul_pow]

theorem size_pow (k : ℕ) : size n z (f ^ k) = (size n z f) ^ k := by
  rw [size, map_pow, norm_pow, pow_right_comm]
  rfl

theorem size_p : size n z p.val = (p.val : ℝ)⁻¹ ^ n.totient := by
  rw [size, map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

section
variable (h : PP p n)
include h

theorem aeval_fac : aeval z (fac p n) = 0 ↔ IsPrimitiveRoot z n := by
  have : NeZero n := ⟨h.pos.ne'⟩
  rw [fac, aeval_def, ← eval_map, map_cyclotomic]
  exact isRoot_cyclotomic_iff

variable (hz : IsPrimitiveRoot z n)
include hz

theorem size_tip : size n z (tip p n) = (p.val : ℝ)⁻¹ := by
  rw [tip]
  split_ifs with hn
  · subst n
    simp [size_p]
  obtain ⟨_ | k, rfl⟩ := h
  · exact absurd (pow_zero _) hn
  rw [size, map_sub, aeval_X, map_one, norm_sub_rev, Common.norm_one_sub_primitive _ _ hz,
    ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

theorem size_drop : size n z (fac p n * g + f) = size n z f := by
  simp [size, (aeval_fac h).mpr hz]

theorem size_le : size n z f ≤ 1 := by
  rw [size]
  apply pow_le_one₀ (norm_nonneg _)
  have e : ‖z‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one h.pos.ne').mp
      (by rw [← norm_pow, hz.pow_eq_one, norm_one, one_pow])
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hf hg)
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C,
      norm_mul, norm_pow, e, one_pow, mul_one, IsScalarTower.algebraMap_apply _ ℚ_[p],
      norm_algebraMap']
    exact a.2

theorem size_mem (hf : f ∈ both (fac p n) g) : size n z f ≤ size n z g := by
  obtain ⟨a, b, rfl⟩ := mem_both.mp hf
  rw [size_drop h hz, size_mul]
  exact mul_le_of_le_one_right (by rw [size]; positivity) (size_le h hz)

theorem size_unit (hf : res p f ≠ 0) : size n z f = 1 := by
  refine le_antisymm (size_le h hz) ?_
  rw [← show size n z (1 : RingOf p) = 1 by simp [size]]
  exact size_mem h hz (cancel h (Ideal.mem_of_dvd _ (fac_dvd h) both_fst) hf
    (by rw [mul_one]; exact both_snd))

theorem size_one : size n z f = 1 ↔ res p f ≠ 0 := by
  refine ⟨fun e hf => ?_, size_unit h hz⟩
  have := size_mem h hz (f := f) (g := tip p n) (by
    obtain ⟨a, b, rfl⟩ := peel h hf; exact mem_both.mpr ⟨a, b, rfl⟩)
  rw [e, size_tip h hz] at this
  exact not_lt.mpr this (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.2.one_lt))

theorem Cuts.size_eq {k : ℕ} (c : Cuts n f k) :
    size n z f = (p.val : ℝ)⁻¹ ^ k := by
  obtain ⟨a, u, hu, rfl⟩ := c
  rw [size_drop h hz, size_mul, size_unit h hz hu, size_pow, size_tip h hz, one_mul]

theorem size_zero : size n z f = 0 ↔ fac p n ∣ f := by
  constructor
  · intro e
    by_contra hf
    obtain ⟨k, c⟩ := cuts h hf
    rw [c.size_eq h hz] at e
    have := p.2.pos
    exact (by positivity : (p.val : ℝ)⁻¹ ^ k ≠ 0) e
  · rintro ⟨a, rfl⟩
    have : 0 < n.totient := Nat.totient_pos.mpr h.pos
    simp [size, (aeval_fac h).mpr hz, zero_pow this.ne']

theorem aeval_zero : aeval z f = 0 ↔ fac p n ∣ f := by
  rw [← size_zero h hz, size, pow_eq_zero_iff (Nat.totient_pos.mpr h.pos).ne', norm_eq_zero]

theorem size_T (d : m ∣ n) (lt : m < n) : size n z (T p m) = (p.val : ℝ)⁻¹ ^ m := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow p.2).mp d
  have hb' : b < a := hb.lt_of_ne (by rintro rfl; exact lt.false)
  obtain ⟨c, rfl⟩ : ∃ c, a = b+c+1 := ⟨a-b-1, by omega⟩
  have e : IsPrimitiveRoot (z ^ p.val ^ b) (p.val ^ (c+1)) :=
    hz.pow (NeZero.pos _) (by rw [add_assoc, ← pow_add])
  rw [size, T, map_sub, map_pow, aeval_X, map_one, norm_sub_rev,
    Nat.totient_prime_pow_succ p.2, pow_add, mul_assoc, ← Nat.totient_prime_pow_succ p.2,
    mul_comm, pow_mul, Common.norm_one_sub_primitive _ _ e,
    ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]

end

variable (h : PP p n)
include h

theorem PP.root : ∃ z : PadicAlgCl p, IsPrimitiveRoot z n := by
  have : NeZero n := ⟨h.pos.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem fac_distinct (h' : PP p m) (d : fac p n ∣ fac p m) : n = m := by
  obtain ⟨z, hz⟩ := h.root
  exact hz.unique ((aeval_fac h').mp ((aeval_zero h hz).mpr d))

theorem fac_prime : Prime (fac p n) := by
  obtain ⟨z, hz⟩ := h.root
  refine ⟨cyclotomic_ne_zero _ _, fun hu => ?_, fun a b => ?_⟩
  · exact (hu.map (res p)).ne_zero (res_fac h)
  · rw [← aeval_zero h hz, map_mul, mul_eq_zero, aeval_zero h hz, aeval_zero h hz]
    exact id

theorem not_fac_p : ¬ fac p n ∣ (p.val : RingOf p) := by
  obtain ⟨z, hz⟩ := h.root
  rw [← aeval_zero h hz, map_natCast]
  exact_mod_cast p.2.ne_zero

theorem not_fac_tip : ¬ fac p n ∣ tip p n := by
  obtain ⟨z, hz⟩ := h.root
  rw [← size_zero h hz, size_tip h hz]
  have := p.2.pos
  positivity

theorem p_mem_rod : (p.val : RingOf p) ∈ rod p n 1 := by
  rw [rod_one h, RingHom.mem_ker, map_natCast, ZMod.natCast_self]

theorem p_pow_mem_rod (k : ℕ) : (p.val : RingOf p) ^ k ∈ rod p n k := by
  have hp := p_mem_rod h
  rw [rod, pow_one] at hp
  obtain ⟨a, b, e⟩ := mem_both.mp hp
  have : fac p n ∣ (p.val : RingOf p) - tip p n * b := ⟨a, by linear_combination -e⟩
  obtain ⟨c, ec⟩ := this.trans (sub_dvd_pow_sub_pow _ _ k)
  rw [mul_pow] at ec
  exact mem_both.mpr ⟨_, _, (sub_eq_iff_eq_add.mp ec).symm⟩

def index {p : Nat.Primes} (J : Ideal (RingOf p)) : ℕ :=
  Nat.card (RingOf p ⧸ J)

private theorem step (k : ℕ) :
    tip p n * f ∈ rod p n (k+1) ↔ f ∈ rod p n k := by
  rw [rod, rod, pow_succ', mem_both, mem_both]
  constructor
  · rintro ⟨a, b, e⟩
    have d : fac p n ∣ tip p n * (f - tip p n ^ k * b) := ⟨a, by linear_combination -e⟩
    obtain ⟨u, hu⟩ := (fac_prime h).dvd_or_dvd d |>.resolve_left (not_fac_tip h)
    exact ⟨u, b, by linear_combination -hu⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨tip p n * a, b, by ring⟩

theorem index_rod (k : ℕ) : index (rod p n k) = p.val ^ k := by
  induction k with
  | zero =>
    have : rod p n 0 = ⊤ := (Ideal.eq_top_iff_one _).mpr (by rw [rod, pow_zero]; exact both_snd)
    simp [this, index]
  | succ k ih =>
    unfold index at *
    rw [pow_succ', ← ih]
    let mk (k : ℕ) := Ideal.Quotient.mk (rod p n k)
    choose out ho using show Function.Surjective (mk k) from Ideal.Quotient.mk_surjective
    let F (x : ZMod p × (RingOf p ⧸ rod p n k)) := mk (k+1) (x.1.val + tip p n * out x.2)
    suffices hf : Function.Bijective F by
      rw [← Nat.card_congr (Equiv.ofBijective _ hf), Nat.card_prod, Nat.card_zmod]
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ e
      change mk _ (x.val + tip p n * out a) = mk _ (y.val + tip p n * out b) at e
      rw [Ideal.Quotient.eq] at e
      have lek : rod p n (k+1) ≤ RingHom.ker (res p) :=
        both_le.mpr ⟨RingHom.mem_ker.mpr (res_fac h), RingHom.mem_ker.mpr (by simp [res_tip])⟩
      have : x = y := by simpa [res_tip, sub_eq_zero] using RingHom.mem_ker.mp (lek e)
      subst y
      rw [add_sub_add_left_eq_sub, ← mul_sub, step h, ← Ideal.Quotient.eq] at e
      exact Prod.ext rfl ((ho a).symm.trans (e.trans (ho b)))
    · intro c
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
      let x := res p f
      obtain ⟨a, b, e⟩ := peel h (f := f - (x.val : RingOf p)) (by simp [x])
      refine ⟨⟨x, mk k b⟩, ?_⟩
      change mk _ (x.val + tip p n * out (mk k b)) = mk _ f
      rw [Ideal.Quotient.eq, show (x.val : RingOf p) + tip p n * out (mk k b) - f =
        tip p n * (out (mk k b) - b) - fac p n * a by linear_combination -e]
      exact Ideal.sub_mem _ ((step h k).mpr (Ideal.Quotient.eq.mp (ho _)))
        (Ideal.mul_mem_right _ _ both_fst)

theorem index_line : index (line (fac p n)) = 0 := by
  obtain ⟨z, hz⟩ := h.root
  let f := Ideal.Quotient.lift (line (fac p n))
    (aeval z : RingOf p →ₐ[ℤ_[p]] PadicAlgCl p).toRingHom
    (fun _ hx => (aeval_zero h hz).mpr (mem_line.mp hx))
  have : Infinite (RingOf p ⧸ line (fac p n)) := by
    apply Infinite.of_injective (fun n : ℕ => (n : RingOf p ⧸ line (fac p _)))
    intro a b e
    simpa using congrArg f e
  exact Nat.card_eq_zero_of_infinite

theorem index_inj {J L : Ideal (RingOf p)} (hJ : fac p n ∈ J) (hL : fac p n ∈ L)
    (e : index J = index L) : J = L := by
  rcases classify h hJ with rfl | ⟨k, rfl⟩ <;>
    rcases classify h hL with rfl | ⟨l, rfl⟩
  · rfl
  · rw [index_line h, index_rod h] at e
    exact absurd e.symm (pow_ne_zero _ p.2.ne_zero)
  · rw [index_line h, index_rod h] at e
    exact absurd e (pow_ne_zero _ p.2.ne_zero)
  · rw [index_rod h, index_rod h] at e
    rw [(pow_right_strictMono₀ p.2.one_lt).injective e]

theorem index_size (hz : IsPrimitiveRoot z n) : (index (both (fac p n) f) : ℝ) = (size n z f)⁻¹ := by
  by_cases d : fac p n ∣ f
  · rw [both, ad_eq (mem_line.mpr d), index_line h, (size_zero h hz).mpr d]
    simp
  obtain ⟨k, c⟩ := cuts h d
  rw [c.both_eq h, index_rod h, c.size_eq h hz]
  simp

theorem index_p : index (both (fac p n) p.val) = p.val ^ n.totient := by
  obtain ⟨z, hz⟩ := h.root
  have e := index_size h hz (f := (p.val : RingOf p))
  rw [size_p, inv_pow, inv_inv] at e
  exact_mod_cast e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal
