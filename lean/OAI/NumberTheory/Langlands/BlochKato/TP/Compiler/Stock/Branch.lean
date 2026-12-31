module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-!
# Binomial recursion

On a dyadic interval of indices in a binomial row, factor out the
common scalar gcd and common powers at either end. This gives a sum
of two terms using child polynomials, scalar ratios and powers.
The normalized coefficients, thus also the ratios, are bounded by
n to the power of the interval diameter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

structure Branch (n : ℕ) where
  lo : ℕ
  hi : ℕ
  m : ℕ
  s : ℕ
  span : lo + m = hi
  size : m + 1 = 2 ^ s
  upper : hi ≤ n

namespace Branch
open Finset

variable {n : ℕ}

def root (s : ℕ) (h : n + 1 = 2 ^ s) : Branch n :=
  ⟨0,n,n,s,zero_add _,h,le_rfl⟩

variable (b : Branch n)

def half : ℕ := 2 ^ (b.s - 1)

lemma half_pos : 0 < b.half := pow_pos (by decide) _

lemma ordered : b.lo ≤ b.hi := by have := b.span; omega

lemma m_le : b.m ≤ n := by have := b.span; have := b.upper; omega

lemma leaf_m (h : b.s = 0) : b.m = 0 := by simpa [h] using b.size

lemma half_half (h : b.s ≠ 0) : b.half + b.half = b.m + 1 := by
  rw [← mul_two, half, ← pow_succ, Nat.sub_add_cancel (by omega), b.size]

def kid (h : b.s ≠ 0) (right : Bool) : Branch n where
  lo := if right then b.lo + b.half else b.lo
  hi := if right then b.hi else b.hi - b.half
  m := b.half - 1
  s := b.s - 1
  span := by have := b.half_half h; have := b.span; split <;> omega
  size := Nat.sub_add_cancel b.half_pos
  upper := by have := b.upper; split <;> omega

lemma kid_m (h : b.s ≠ 0) (r : Bool) : (b.kid h r).m + b.half = b.m := by
  have := b.half_half h
  change b.half - 1 + b.half = _
  omega

lemma kid_s (h : b.s ≠ 0) (r : Bool) : (b.kid h r).s + 1 = b.s :=
  Nat.sub_add_cancel (by omega)

def band : Finset ℕ := Icc b.lo b.hi

lemma mem_lo : b.lo ∈ b.band := mem_Icc.mpr ⟨le_rfl,b.ordered⟩

lemma le_of_mem {i} (hi : i ∈ b.band) : i ≤ n :=
  (mem_Icc.mp hi).2.trans b.upper

lemma band_leaf (h : b.s = 0) : b.band = {b.lo} := by
  rw [band, ← b.span, b.leaf_m h]; simp

lemma kids (h : b.s ≠ 0) :
    Disjoint (b.kid h false).band (b.kid h true).band ∧
    (b.kid h false).band ∪ (b.kid h true).band = b.band := by
  have := b.half_half h
  have := b.span
  constructor
  · rw [Finset.disjoint_iff_ne]
    simp [band,kid]; omega
  · ext; simp [band,kid]; omega

lemma kid_subset (h : b.s ≠ 0) (r : Bool) : (b.kid h r).band ⊆ b.band := by
  rw [← (b.kids h).2]
  cases r
  · exact subset_union_left
  · exact subset_union_right

def d : ℕ := b.band.gcd (Nat.choose n)
def c (i : ℕ) : ℕ := n.choose i / b.d

lemma d_dvd {i} (hi : i ∈ b.band) : b.d ∣ n.choose i :=
  gcd_dvd hi

lemma d_pos : 0 < b.d :=
  Nat.pos_of_dvd_of_pos (b.d_dvd b.mem_lo) (Nat.choose_pos (b.le_of_mem b.mem_lo))

lemma d_mul {i} (hi : i ∈ b.band) : b.d * b.c i = n.choose i :=
  Nat.mul_div_cancel' (b.d_dvd hi)

lemma d_leaf (h : b.s = 0) : b.d = n.choose b.lo := by
  simp [d,b.band_leaf h]

lemma d_root (s) (h : n + 1 = 2 ^ s) : (root s h).d = 1 := by
  have h' := (root s h).d_dvd (root s h).mem_lo
  simpa [root] using h'

lemma d_le : b.d ≤ 2 ^ n :=
  (Nat.le_of_dvd (Nat.choose_pos (b.le_of_mem b.mem_lo)) (b.d_dvd b.mem_lo)).trans
    (Nat.choose_le_two_pow ..)

lemma c_pos {i} (hi : i ∈ b.band) : 0 < b.c i :=
  Nat.pos_of_dvd_of_pos ⟨_, (b.d_mul hi).symm.trans (mul_comm ..)⟩
    (Nat.choose_pos (b.le_of_mem hi))

lemma c_le {i} (hi : i ∈ b.band) : b.c i ≤ n ^ b.m := by
  let D := b.hi.factorial * (n - b.lo).factorial
  let step j := b.hi.descFactorial (b.hi - j) * (n - b.lo).descFactorial (j - b.lo)
  have hu := b.upper
  have key (j) (hj : j ∈ b.band) : n.choose j * D = n.factorial * step j := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    have hj₁ := Nat.factorial_mul_descFactorial (show b.hi - j ≤ b.hi by omega)
    have hj₂ := Nat.factorial_mul_descFactorial (show j - b.lo ≤ n - b.lo by omega)
    rw [show b.hi - (b.hi - j) = j by omega] at hj₁
    rw [show n - b.lo - (j - b.lo) = n - j by omega] at hj₂
    unfold D step
    rw [← hj₁, ← hj₂, ← Nat.choose_mul_factorial_mul_factorial (hr.trans hu)]
    ring
  have hd : n.factorial ≤ b.d * D := by
    apply Nat.le_of_dvd (Nat.mul_pos b.d_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
    have eq := gcd_mul_right (s := b.band) (f := n.choose) (a := D)
    simp at eq
    rw [d, ← eq]
    exact dvd_gcd fun j hj => ⟨_, key j hj⟩
  apply le_trans (b := step i)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
    rw [← key i hi, ← b.d_mul hi, mul_right_comm]
    exact Nat.mul_le_mul_right _ hd
  · have := b.span
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    rw [show b.m = (b.hi - i) + (i - b.lo) by omega, pow_add]
    exact Nat.mul_le_mul
      ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left hu _))
      ((Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))

section

variable (h : b.s ≠ 0) (r : Bool)

/-- Scalar ratio from child. -/
def ratio := (b.kid h r).d / b.d

lemma d_ratio : b.d * b.ratio h r = (b.kid h r).d :=
  Nat.mul_div_cancel' (dvd_gcd fun _ hi => b.d_dvd (b.kid_subset h r hi))

lemma ratio_pos : 0 < b.ratio h r :=
  Nat.pos_of_dvd_of_pos ⟨_,(b.d_ratio h r).symm.trans (mul_comm ..)⟩ (b.kid h r).d_pos

lemma ratio_mul {i} (hi : i ∈ (b.kid h r).band) :
    b.ratio h r * (b.kid h r).c i = b.c i := by
  apply Nat.eq_of_mul_eq_mul_left b.d_pos
  rw [← mul_assoc, b.d_ratio, (b.kid h r).d_mul hi, b.d_mul (b.kid_subset h r hi)]

lemma ratio_le : b.ratio h r ≤ n ^ b.m := by
  have hi := (b.kid h r).mem_lo
  apply le_trans _ (b.c_le (b.kid_subset h r hi))
  rw [← b.ratio_mul h r hi]
  exact Nat.le_mul_of_pos_right _ ((b.kid h r).c_pos hi)

end

variable {A : Type*} [CommSemiring A]

def term (x y : A) (i : ℕ) : A :=
  x ^ (i-b.lo) * y ^ (b.hi-i) * b.c i

def poly (x y : A) : A :=
  ∑ i ∈ b.band, b.term x y i

lemma poly_leaf (x y : A) (h : b.s = 0) : b.poly x y = 1 := by
  rw [poly, b.band_leaf h, sum_singleton]
  have he : b.hi = b.lo := by rw [← b.span, b.leaf_m h, add_zero]
  have hp := b.d_pos
  simp [term, he, c, ← b.d_leaf h, Nat.div_self hp]

lemma poly_root (s) (h : n + 1 = 2 ^ s) (x y : A) :
    (root s h).poly x y = (x + y) ^ n := by
  have band : (root s h).band = range (n+1) := by
    ext; simp [Branch.band,root]
  rw [poly, band, add_pow]
  simp only [term, c, d_root, Nat.div_one]
  simp [root]

/-- Emission. The left child uses y to cover the right half. -/
def give (x y : A) (r : Bool) : A := if r then x else y

/-- One piece, in factored form. -/
def piece (x y : A) (h : b.s ≠ 0) (r : Bool) : A :=
  (b.kid h r).poly x y * give x y r ^ b.half * b.ratio h r

lemma piece_eq (x y : A) (h : b.s ≠ 0) (r : Bool) :
    b.piece x y h r = ∑ i ∈ (b.kid h r).band, b.term x y i := by
  rw [piece, poly, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [term, term, ← b.ratio_mul h r hi, Nat.cast_mul]
  have := b.half_half h
  have := b.span
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  cases r with
  | false =>
    change i ≤ b.hi - b.half at hr
    rw [show b.hi - i = (b.kid h false).hi - i + b.half from by
      change _ = b.hi - b.half - i + b.half; omega,
      pow_add, show give x y false = y from rfl,
      show (b.kid h false).lo = b.lo from rfl]
    ring
  | true =>
    change b.lo + b.half ≤ i at hl
    rw [show i - b.lo = i - (b.kid h true).lo + b.half from by
      change _ = i - (b.lo + b.half) + b.half; omega,
      pow_add, show give x y true = x from rfl,
      show (b.kid h true).hi = b.hi from rfl]
    ring

lemma pieces (x y : A) (h : b.s ≠ 0) :
    b.piece x y h false + b.piece x y h true = b.poly x y := by
  rw [piece_eq, piece_eq, ← sum_union (b.kids h).1, (b.kids h).2, poly]

end Branch
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
