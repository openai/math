module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two binomial operations for the catalyst identity

1. `clip`: factoring a large power under nilpotent variation,
   leaving a small-degree polynomial.
2. `block`: polynomial after grouping by large powers, leaving
   a smaller binomial residue.

For use with both screenings of catalyst offers (total degree,
integrality; degree in the new variables), we work abstractly with
systems of predicates respecting formal homogeneity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst

open Finset

variable {R S : Type} [CommRing R] [CommRing S]

structure Colors (R : Type) [CommRing R] where
  has : R → ℕ → Prop
  zero n : has 0 n
  one : has 1 0
  add {x y n} : has x n → has y n → has (x+y) n
  neg {x n} : has x n → has (-x) n
  mul {x y n m} : has x n → has y m → has (x*y) (n+m)

namespace Colors

variable (C : Colors R)

theorem sub {x y : R} {n} (hx : C.has x n) (hy : C.has y n) : C.has (x-y) n := by
  rw [sub_eq_add_neg]; exact C.add hx (C.neg hy)

theorem natCast (n : ℕ) : C.has (n : R) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact C.zero _
  | succ n ih => rw [Nat.cast_succ]; exact C.add ih C.one

theorem sum {I} {s : Finset I} {f : I → R} {n} (h : ∀ i ∈ s, C.has (f i) n) :
    C.has (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact C.zero _
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact C.add (h _ (mem_insert_self ..)) (ih (fun i hi ↦ h i (mem_insert_of_mem hi)))

theorem pow {x} (hx : C.has x 1) (n) : C.has (x^n) n := by
  induction n with
  | zero => rw [pow_zero]; exact C.one
  | succ n ih => rw [pow_succ]; exact C.mul ih hx

theorem also {x n n'} (hx : C.has x n) (h : n = n') : C.has x n' := h ▸ hx

end Colors

variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

/-- The binomial through degree e in z, with a power of x factored out. -/
def clip (n e : ℕ) (x z : R) :=
  ∑ i ∈ range (min n e + 1), z^i * x^(min n e-i) * (n.choose i : R)

theorem map_clip (f : F) (n e : ℕ) (x z : R) :
    f (clip n e x z) = clip n e (f x) (f z) := by simp [clip]

theorem Colors.clip (C : Colors R) (n e) {x z} (hx : C.has x 1) (hz : C.has z 1) :
    C.has (clip n e x z) (min n e) := by
  apply C.sum; intro i hi; rw [mem_range] at hi
  exact C.also (C.mul (C.mul (C.pow hz _) (C.pow hx _)) (C.natCast _)) (by omega)

theorem add_pow_clip (n : ℕ) {e} (x z : R) (hz : z^(e+1) = 0) :
    (x+z)^n = x^(n-e) * clip n e x z := by
  rw [add_comm, add_pow, clip, mul_sum]
  have h : range (min n e + 1) ⊆ range (n + 1) := range_mono (by omega)
  rw [← sum_subset h]
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    rw [show n-i = n-e + (min n e - i) from by omega, pow_add]
    ac_rfl
  · intro i hi he
    simp only [mem_range] at hi he
    rw [show i = e+1+(i-(e+1)) from by omega, pow_add, hz]; simp

/-- Choose the chamber for exponent i. -/
def bucket (N k i : ℕ) : ℕ := min (i/k) (N-1)

theorem bucket_lt {N} (h : 0 < N) (k i : ℕ) : bucket N k i < N := by
  unfold bucket; omega

theorem limits (N k i : ℕ) (hi : i ≤ N*k) {j : ℕ} (hj : j < N)
    (hb : bucket N k i = j) : j*k ≤ i ∧ i ≤ j*k + k := by
  unfold bucket at hb
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k; simpa using hi
  refine ⟨(Nat.le_div_iff_mul_le hk).mp (by omega), ?_⟩
  rw [← Nat.succ_mul]
  rcases Nat.eq_or_lt_of_le hj with he | he
  · rw [he]; exact hi
  · exact ((Nat.div_lt_iff_lt_mul hk).mp (by omega)).le

/-- Grouping residue for the j-th block. -/
def block {N : ℕ} (k : ℕ) (j : Fin N) (a b : R) :=
  ∑ i ∈ range (N*k + 1),
    if bucket N k i = j then
      a^(i-j.val*k) * b^(k-(i-j.val*k)) * ((N*k).choose i : R)
    else 0

theorem map_block (f : F) {N} (k) (j : Fin N) (a b : R) :
    f (block k j a b) = block k j (f a) (f b) := by simp [block, apply_ite]

theorem Colors.block (C : Colors R) {N} (k) (j : Fin N) {a b}
    (ha : C.has a 1) (hb : C.has b 1) : C.has (block k j a b) k := by
  apply C.sum
  intro i hi; rw [mem_range] at hi
  split
  next e =>
    have := limits N k i (by omega) j.isLt e
    exact C.also (C.mul (C.mul (C.pow ha _) (C.pow hb _)) (C.natCast _)) (by omega)
  · exact C.zero _

theorem add_pow_block {N} (h : 0 < N) (k : ℕ) (a b : R) :
    (a+b)^(N*k) = ∑ j : Fin N,
      a^(j.val*k) * b^((N-1-j.val)*k) * block k j a b := by
  simp only [block, mul_sum]
  rw [sum_comm, add_pow]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  let j : Fin N := ⟨bucket N k i, bucket_lt h _ _⟩
  rw [sum_eq_single j, ite_eq_left (show bucket N k i = j from rfl)]
  · have := limits N k i (by omega) j.isLt rfl
    have e₀ : (N-1-j.val)*k + k + j.val*k = N*k := by
      rw [← Nat.succ_mul, ← Nat.add_mul, show (N-1-j.val).succ + j.val = N from by omega]
    have e : a^i = a^(j.val*k) * a^(i-j.val*k) := by rw [← pow_add, Nat.add_sub_of_le this.1]
    rw [e, show N*k-i = (N-1-j.val)*k + (k-(i-j.val*k)) from by omega, pow_add]
    ac_rfl
  · intro u _ ne
    rw [ite_eq_right, mul_zero]
    exact fun h ↦ ne (Fin.ext h.symm)
  · simp

/-! Two base-m digits; m² chambers. -/

structure Radix where
  m : ℕ
  r : ℕ
  pos : 0 < m

namespace Radix

variable (D : Radix)

def blocks : ℕ := D.m * D.m
def length : ℕ := D.blocks + D.r

theorem blocks_pos : 0 < D.blocks := Nat.mul_pos D.pos D.pos

abbrev J := Fin D.blocks

def flip (j : D.J) : D.J := ⟨D.blocks-1-j.val, by omega⟩

theorem sum_flip (j : D.J) : j.val + (D.flip j).val + 1 = D.blocks := by
  unfold flip; simp only; omega

/-- Denominations for a block count digit, units and multiples of m. -/
abbrev Digit := Bool × Fin D.m
def denom (i : D.Digit) : ℕ := if i.1 then D.m * i.2.val else i.2.val
def lo (j : D.J) : D.Digit := (false, ⟨j.val % D.m, Nat.mod_lt _ D.pos⟩)
def hi (j : D.J) : D.Digit :=
  (true, ⟨j.val / D.m, (Nat.div_lt_iff_lt_mul D.pos).mpr j.isLt⟩)

theorem split (j : D.J) : D.denom (D.lo j) + D.denom (D.hi j) = j.val :=
  Nat.mod_add_div ..

/-- Power retained from the original. -/
def old (i : D.Digit) := D.denom i - D.r

def count (j : D.J) := D.old (D.lo j) + D.old (D.hi j)
def total (j : D.J) := D.count j + D.count (D.flip j)

theorem bounds (j : D.J) : D.total j ≤ D.length ∧ D.length ≤ D.total j + 5*D.r + 1 := by
  unfold length total count old
  have := D.split j
  have := D.split (D.flip j)
  have := D.sum_flip j
  omega

variable (k : ℕ)

def head (x y u v : R) :=
  clip (D.length*k) (D.r*k) ((x+u)+(y+v)) (-(u+v))

def chip (i : D.Digit) (x u : R) :=
  clip (D.denom i*k) (D.r*k) x u

def bead (i : D.Digit) (x u : R) :=
  x^(D.old i*k) * D.chip k i x u

def couple (j : D.J) (x u : R) :=
  D.bead k (D.lo j) x u * D.bead k (D.hi j) x u

def term (j : D.J) (x y u v : R) :=
  D.couple k j x u * D.couple k (D.flip j) y v *
    block k j (x+u) (y+v) * D.head k x y u v

/-- The single tail is the difference between the goal and term sum. -/
def tail (x y u v : R) :=
  (x+y)^(D.length*k) - ∑ j, D.term k j x y u v

theorem map_head (f : F) (x y u v : R) :
    f (D.head k x y u v) = D.head k (f x) (f y) (f u) (f v) := by simp [head, map_clip]

theorem map_chip (i) (f : F) (x u : R) :
    f (D.chip k i x u) = D.chip k i (f x) (f u) := map_clip ..

theorem map_tail (f : F) (x y u v : R) :
    f (D.tail k x y u v) = D.tail k (f x) (f y) (f u) (f v) := by
  simp [tail, term, couple, bead, map_chip, map_head, map_block]

variable {x y u v : R}

theorem bead_nil (i) (x : R) (h : u^(D.r*k+1) = 0) :
    D.bead k i x u = (x+u)^(D.denom i*k) := by
  rw [bead, old, chip, add_pow_clip _ _ _ h, Nat.sub_mul]

theorem couple_nil (j) (x : R) (h : u^(D.r*k+1) = 0) :
    D.couple k j x u = (x+u)^(j.val*k) := by
  rw [couple, D.bead_nil k _ x h, D.bead_nil k _ x h, ← pow_add, ← Nat.add_mul, D.split]

/-- Multiple of the high fresh-degree ideal. -/
theorem tail_nil (x y : R)
    (hu : u^(D.r*k+1) = 0) (hv : v^(D.r*k+1) = 0) (hs : (-(u+v))^(D.r*k+1) = 0) :
    D.tail k x y u v = 0 := by
  rw [tail, sub_eq_zero]
  conv_lhs =>
    rw [show x+y = ((x+u)+(y+v)) + (-(u+v)) by rw [add_add_add_comm, add_neg_cancel_right],
      add_pow_clip _ _ _ hs,
      show D.length*k-D.r*k = D.blocks*k by rw [length, Nat.add_mul, Nat.add_sub_cancel],
      add_pow_block D.blocks_pos]
  rw [sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [term, D.couple_nil k _ x hu, D.couple_nil k _ y hv]; rfl

variable (C : Colors R)

theorem head_has (hx : C.has x 1) (hy : C.has y 1) (hu : C.has u 1) (hv : C.has v 1) :
    C.has (D.head k x y u v) (D.r*k) := by
  unfold head
  exact C.also (C.clip _ _ (C.add (C.add hx hu) (C.add hy hv)) (C.neg (C.add hu hv)))
    (min_eq_right (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

theorem chip_has (i) (hx : C.has x 1) (hu : C.has u 1) :
    C.has (D.chip k i x u) (min (D.denom i*k) (D.r*k)) :=
  C.clip _ _ hx hu

theorem bead_has (i) (hx : C.has x 1) (hu : C.has u 1) :
    C.has (D.bead k i x u) (D.denom i*k) :=
  C.also (C.mul (C.pow hx _) (D.chip_has k C i hx hu)) (by rw [old, Nat.sub_mul]; omega)

theorem couple_has (j) (hx : C.has x 1) (hu : C.has u 1) :
    C.has (D.couple k j x u) (j.val*k) :=
  C.also (C.mul (D.bead_has k C _ hx hu) (D.bead_has k C _ hx hu))
    (by rw [← Nat.add_mul, D.split])

theorem tail_has (hx : C.has x 1) (hy : C.has y 1) (hu : C.has u 1) (hv : C.has v 1) :
    C.has (D.tail k x y u v) (D.length*k) := by
  refine C.sub (C.pow (C.add hx hy) _) (C.sum fun j _ ↦ ?_)
  exact C.also (C.mul (C.mul (C.mul (D.couple_has k C j hx hu)
    (D.couple_has k C _ hy hv)) (C.block _ j (C.add hx hu) (C.add hy hv)))
      (D.head_has k C hx hy hu hv))
    (by rw [length, ← Nat.add_mul, ← Nat.succ_mul, ← Nat.add_mul, Nat.succ_eq_add_one, D.sum_flip])

end Radix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalyst
