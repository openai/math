module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Polynomial coordinates on the prime-power group ring

We work in the polynomial ring, with ideals above `T p n = X^n - 1`
and in particular above its primitive factor `fac p n`. Mod `T p n`
the ring is local with residue map `res`. We use this to show
that modulo `fac` each nonzero element has an exact order
in terms of the uniformizer `tip` (`cuts`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal
open Polynomial

abbrev RingOf (p : Nat.Primes) := Polynomial ℤ_[p]
variable (p : Nat.Primes)

def PP (n : ℕ) := ∃ a, n = p.val ^ a

def T (n : ℕ) : RingOf p := X ^ n - 1

def fac (n : ℕ) : RingOf p := cyclotomic n _

def tip (n : ℕ) : RingOf p := if n = 1 then p.val else X - 1

def res : RingOf p →+* ZMod p := PadicInt.toZMod.comp (evalRingHom 1)

variable {p} {m n : ℕ}

theorem pp (p : Nat.Primes) (a : ℕ) : PP p (p.val ^ a) := ⟨a, rfl⟩

theorem PP.pos (h : PP p n) : 0 < n := by
  obtain ⟨a, rfl⟩ := h
  exact NeZero.pos _

theorem PP.of_dvd (h : PP p n) (d : m ∣ n) : PP p m := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow p.2).mp d
  exact pp p b

theorem PP.mul (h : PP p n) : PP p (n * p.val) := by
  obtain ⟨a, rfl⟩ := h
  rw [← pow_succ]
  exact pp p _

theorem T_one : T p 1 = X - 1 := by simp [T]

theorem fac_one : fac p 1 = X - 1 := cyclotomic_one _

theorem T_dvd (d : m ∣ n) : T p m ∣ T p n := by
  obtain ⟨k, rfl⟩ := d
  simp only [T, pow_mul]
  exact sub_one_dvd_pow_sub_one _ _

theorem fac_mul (h : PP p n) :
    fac p (n * p.val) = ∑ i ∈ Finset.range p.val, (X ^ n) ^ i := by
  obtain ⟨a, rfl⟩ := h
  rw [← pow_succ]
  exact cyclotomic_prime_pow_eq_geom_sum p.2

theorem T_mul (h : PP p n) :
    T p (n * p.val) = fac p (n * p.val) * T p n := by
  rw [fac_mul h, T, T, geom_sum_mul, ← pow_mul]

theorem fac_dvd (h : PP p n) : fac p n ∣ T p n := by
  obtain ⟨_ | a, rfl⟩ := h
  · rw [pow_zero, T_one, fac_one]
  rw [pow_succ, T_mul (pp p _)]
  exact dvd_mul_right _ _

variable {f g : RingOf p}

theorem coprime (h : PP p n) (hf : res p f ≠ 0) : IsCoprime (T p n) f := by
  rw [T, ← C_1, ← isUnit_resultant_iff_isCoprime (monic_X_pow_sub_C 1 h.pos.ne'),
    ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
    ← resultant_map_map, natDegree_X_pow_sub_C]
  have e : map PadicInt.toZMod (X ^ n - C (1 : ℤ_[p])) = (X - C 1) ^ n := by
    obtain ⟨a, rfl⟩ := h
    rw [sub_pow_char_pow]
    simp
  rw [e, resultant_X_sub_C_pow_left _ _ _ _ natDegree_map_le, eval_map,
    ← (map_one (PadicInt.toZMod (p := p))), eval₂_at_apply]
  exact pow_ne_zero n hf

theorem res_tip : res p (tip p n) = 0 := by
  simp [res, tip, apply_ite]

theorem res_fac (h : PP p n) : res p (fac p n) = 0 := by
  apply (show PadicInt.toZMod (eval 1 _) = 0 from ?_)
  obtain ⟨_ | a, rfl⟩ := h
  · simp [fac_one]
  rw [fac, eval_one_cyclotomic_prime_pow, map_natCast, ZMod.natCast_self]

theorem peel (h : PP p n) (hf : res p f = 0) :
    ∃ a b, f = fac p n * a + tip p n * b := by
  change PadicInt.toZMod (eval 1 f) = 0 at hf
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at hf
  obtain ⟨u, hu⟩ := hf
  by_cases hn : n = 1
  · rw [hn, fac_one, tip, _root_.ite_eq_left rfl]
    have : X - 1 ∣ f - p.val * C u := by
      rw [← C_1, dvd_iff_isRoot]
      simp [IsRoot, hu]
    obtain ⟨a, ha⟩ := this
    exact ⟨a, _, sub_eq_iff_eq_add.mp ha⟩
  have : X - 1 ∣ f - fac p n * C u := by
    obtain ⟨_ | k, rfl⟩ := h
    · exact absurd (pow_zero _) hn
    rw [← C_1, dvd_iff_isRoot]
    simp [IsRoot, hu, fac, eval_one_cyclotomic_prime_pow]
  obtain ⟨b, hb⟩ := this
  rw [tip, _root_.ite_eq_right hn]
  exact ⟨_, b, sub_eq_iff_eq_add'.mp hb⟩

section ideals
variable {R : Type*} [CommRing R]

def line (x : R) : Ideal R := Ideal.span {x}
def ad (J : Ideal R) (y : R) : Ideal R := J ⊔ line y
abbrev both (x y : R) := ad (line x) y

variable {J L : Ideal R} {x y z : R}

theorem mem_line : z ∈ line x ↔ x ∣ z := Ideal.mem_span_singleton

theorem line_le : line x ≤ J ↔ x ∈ J := Ideal.span_singleton_le_iff_mem _

theorem mem_ad : z ∈ ad J y ↔ ∃ w ∈ J, ∃ b, w + y * b = z := by
  rw [ad, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, u, hu, rfl⟩
    obtain ⟨b, rfl⟩ := mem_line.mp hu
    exact ⟨w, hw, b, rfl⟩
  · rintro ⟨w, hw, b, rfl⟩
    exact ⟨w, hw, _, mem_line.mpr (dvd_mul_right ..), rfl⟩

theorem ad_le : ad J y ≤ L ↔ J ≤ L ∧ y ∈ L := by
  rw [ad, sup_le_iff, line_le]

theorem mem_both : z ∈ both x y ↔ ∃ a b, x * a + y * b = z := by
  simp_rw [mem_ad, mem_line]
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, b, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, dvd_mul_right .., b, rfl⟩

theorem both_le : both x y ≤ L ↔ x ∈ L ∧ y ∈ L := by
  rw [ad_le, line_le]

theorem both_fst : x ∈ both x y := (both_le.mp le_rfl).1

theorem both_snd : y ∈ both x y := (both_le.mp le_rfl).2

theorem ad_in : y ∈ ad J y := (ad_le.mp le_rfl).2

theorem le_ad : J ≤ ad J y := (ad_le.mp le_rfl).1

theorem ad_eq (h : y ∈ J) : ad J y = J := le_antisymm (ad_le.mpr ⟨le_rfl, h⟩) le_ad

theorem ad_ad (h : x ∣ y) : ad (ad J y) x = ad J x := by
  refine le_antisymm (ad_le.mpr ⟨ad_le.mpr ⟨le_ad, ?_⟩, ad_in⟩)
    (ad_le.mpr ⟨le_ad.trans le_ad, ad_in⟩)
  exact Ideal.mem_of_dvd _ h ad_in

end ideals

variable {J : Ideal (RingOf p)}

theorem cancel (h : PP p n) (ht : T p n ∈ J) (hf : res p f ≠ 0) (hg : f * g ∈ J) :
    g ∈ J := by
  obtain ⟨a, b, e⟩ := coprime h hf
  rw [← one_mul g, ← e, add_mul, mul_assoc, mul_assoc]
  exact J.add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ht)) (Ideal.mul_mem_left _ _ hg)

def Cuts (n : ℕ) (f : RingOf p) (k : ℕ) : Prop :=
  ∃ a u, res p u ≠ 0 ∧ fac p n * a + u * tip p n ^ k = f

theorem cuts (h : PP p n) (hn : ¬ fac p n ∣ f) : ∃ k, Cuts n f k := by
  induction he : both (fac p n) f using (wellFounded_gt (α := Ideal (RingOf p))).induction generalizing f with
  | h J ih =>
    subst J
    by_cases hf : res p f ≠ 0
    · exact ⟨0, 0, f, hf, by simp⟩
    obtain ⟨a, g, e⟩ := peel h (not_not.mp hf)
    have hg : ¬ fac p n ∣ g := fun h' =>
      hn (by rw [e]; exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right h' _))
    have lt : both (fac p n) f < both (fac p n) g := by
      refine lt_of_le_not_ge (both_le.mpr ⟨both_fst, mem_both.mpr ⟨a, tip p n, ?_⟩⟩) ?_
      · linear_combination -e
      intro l
      obtain ⟨b, c, e'⟩ := mem_both.mp (l both_snd)
      have u : res p (1 - tip p n * c) ≠ 0 := by simp [res_tip]
      apply hg
      rw [← mem_line]
      apply cancel h (mem_line.mpr (fac_dvd h)) u
      rw [mem_line]
      refine ⟨b + a * c, ?_⟩
      linear_combination c * e - e'
    obtain ⟨k, b, u, hu, e'⟩ := ih _ lt hg rfl
    refine ⟨k+1, a + tip p n * b, u, hu, ?_⟩
    rw [pow_succ]
    linear_combination tip p n * e' - e

def rod (p : Nat.Primes) (n k : ℕ) := both (fac p n) (tip p n ^ k)

theorem Cuts.both_eq (h : PP p n) {k : ℕ} (c : Cuts n f k) :
    both (fac p n) f = rod p n k := by
  obtain ⟨a, u, hu, e⟩ := c
  refine le_antisymm (both_le.mpr ⟨both_fst, mem_both.mpr ⟨a, u, by linear_combination e⟩⟩)
    (both_le.mpr ⟨both_fst, cancel h (Ideal.mem_of_dvd _ (fac_dvd h) both_fst) hu ?_⟩)
  exact mem_both.mpr ⟨-a, 1, by linear_combination -e⟩

theorem classify (h : PP p n) (hJ : fac p n ∈ J) :
    J = line (fac p n) ∨ ∃ k, J = rod p n k := by
  classical
  by_cases hle : J ≤ line (fac p n)
  · exact .inl (le_antisymm hle (line_le.mpr hJ))
  have ex : ∃ k, rod p n k ≤ J := by
    by_contra! hb
    apply hle
    intro f hf
    rw [mem_line]
    by_contra hn
    obtain ⟨k, c⟩ := cuts h hn
    exact hb k (by rw [← c.both_eq h]; exact both_le.mpr ⟨hJ, hf⟩)
  refine .inr ⟨_, le_antisymm ?_ (Nat.find_spec ex)⟩
  intro f hf
  by_cases hn : fac p n ∣ f
  · exact Ideal.mem_of_dvd _ hn both_fst
  obtain ⟨k, c⟩ := cuts h hn
  have hle : Nat.find ex ≤ k := Nat.find_min' ex (by
    rw [← c.both_eq h]; exact both_le.mpr ⟨hJ, hf⟩)
  have : both (fac p n) f ≤ rod p n (Nat.find ex) := by
    rw [c.both_eq h]
    exact both_le.mpr ⟨both_fst, Ideal.mem_of_dvd _ (pow_dvd_pow _ hle) both_snd⟩
  exact this both_snd

theorem rod_one (h : PP p n) : rod p n 1 = RingHom.ker (res p) := by
  rw [rod, pow_one]
  refine le_antisymm (both_le.mpr ⟨RingHom.mem_ker.mpr (res_fac h),
    RingHom.mem_ker.mpr res_tip⟩) ?_
  intro f hf
  obtain ⟨a, b, rfl⟩ := peel h (RingHom.mem_ker.mp hf)
  exact mem_both.mpr ⟨a, b, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Shoal
