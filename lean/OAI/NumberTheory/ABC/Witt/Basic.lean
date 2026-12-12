module

public import OAI.NumberTheory.ABC.Witt.Vec
public import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Basic identities of Witt vectors

This file covers the pure-slot formulas and basic ring consequences
in §2 of the paper, for the truncated wrapper `W`. We record:
* Disjoint addition and decomposition as sum of single slots.
* Teichmüller multiplication (arbitrary ring).
* Pure-slot multiplication in characteristic `p`.
* API for the filtration by vanishing initial slots.
* Unit criterion and description of multiplication by `p`.

We use Mathlib's full Witt vectors and in particular the projection
and Verschiebung formulas from
`Mathlib.RingTheory.WittVector.Identities`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Witt.W

variable {p s : ℕ} {R : Type*} [CommRing R]

/-- Vector with one possibly nonzero slot. The index need not
be in range, to allow a simpler multiplication formula. -/
@[expose] def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0

@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl

variable [Fact p.Prime]

/-! ## Full Witt vector auxiliary formulas -/

section
open WittVector MvPolynomial

private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp

private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this

private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]

private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  ext j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [ite_eq_right (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_right (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]

end

/-! ## Disjoint addition -/

private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  ext; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl

theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl

private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (ite_eq_right hj)
    · exact Or.inl rfl

theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  ext; simp [slot_sum_single]

/-! ## Pure-slot formulas -/

@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by ext; simp

theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]

/-- Multiplication by a Teichmüller representative acts diagonally. -/
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, ite_eq_left (Finset.mem_univ _)]

/-- Pure-slot multiplication; equation (pure) of §2. -/
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]

/-! ## Vanishing initial slots -/

variable {m n : ℕ} {x y : W p s R}

/-- Kernel of truncation to length `n` (zero ideal when `n ≥ s`). -/
@[expose] def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))

theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    ext j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))

theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h

omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)

namespace Starts

theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)

omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)

theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  ext j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)

theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))

theorem neg (hx : Starts n x) : Starts n (-x) :=
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))

theorem sub (hx : Starts n x) (hy : Starts n y) : Starts n (x - y) :=
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))

theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) : Starts n (∑ i ∈ t, f i) :=
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))

theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))

open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    ext ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]

theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩

theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]

end Starts

theorem ideal_mul [CharP R p] (m n : ℕ) :
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))

/-- If one summand vanishes in earlier slots, addition is ordinary on
the given slot. -/
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    ext j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]

section
variable [CharP R p]

theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)

/-- The ideal of vectors with vanishing base has `s`-th power zero. -/
theorem ideal_one_pow : (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl

omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]

theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)

/-- Multiplication by `p` shifts and raises slots to the `p`-th power. -/
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [ite_eq_left (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i

theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  ext ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [ite_eq_right (lt_irrefl _)]; exact hx
  | succ i =>
    rw [ite_eq_left (Nat.zero_lt_succ _)]
    simp [hi]

end

end OAI.NumberTheory.ABC.Witt.W
