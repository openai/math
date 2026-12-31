module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Signed expansion of pulse coefficients

Operate on real numbers dyadic at a known precision. Use successive bits
of the magnitude (low bit first, with separate flags for + and −), so
partial sums run on a segment. Interface for a loop issuing tokens or
subroutines:

* `Chip.onBit n x j` is the enable flag at position `j`.
* `Chip.part n x j` is the sum so far.
* `Chip.part_succ`, `Chip.part_coin`: one pulse, sign depending only on index parity.
* Loop length `2*(n+1)` when `|x| ≤ 1` (`Chip.part_full`).

For exact bit access use `RunsQ`. We can also get it from `RunsR`
given dyadicity (`runsQ_of_dyadAt`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD

open OAI.MathematicalPhysics.NewtonianGravity Two NC Filter

section
variable {n i j : ℕ} {x : ℝ}

/-- Numerator on a dyadic grid. -/
def dint (n : ℕ) (x : ℝ) : ℤ := ⌊x * 2 ^ n⌋

lemma mul_eq_dint (h : DyadAt n x) : x * 2 ^ n = dint n x := by
  obtain ⟨z, hz⟩ := h
  rw [dint, hz, Int.floor_intCast]

lemma eq_dint_div (h : DyadAt n x) : x = dint n x / 2 ^ n :=
  (eq_div_iff (pow_ne_zero _ two_ne_zero)).mpr (mul_eq_dint h)

lemma dyadAt_div (n : ℕ) (z : ℤ) : DyadAt n (z / 2 ^ n) :=
  ⟨z, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)⟩

lemma dyadAt_div_nat (n z : ℕ) : DyadAt n (z / 2 ^ n) := by
  simpa only [Int.cast_natCast] using dyadAt_div n z

lemma dyadAt_tablet (K : Knobs) (n : ℕ) : DyadAt (K.tabBits n) (K.tablet n) :=
  DyadAt.inv_two_pow _

lemma dyadAt_center (h x : ℕ) : DyadAt (k * h) (center h x) := by
  rw [center_eq, radix_cast, ← pow_mul]
  exact dyadAt_div_nat ..

lemma dyadAt_anchors {d} (K : Knobs) (n : ℕ) (l : Lens d) (s : Stacks d) (a) :
    DyadAt (K.tabBits n + k * l a) (anchors K n l s a) :=
  (dyadAt_tablet ..).mul (dyadAt_center ..)

namespace Chip

def mag (n : ℕ) (x : ℝ) := (dint n x).natAbs
def neg (n : ℕ) (x : ℝ) := decide (dint n x < 0)

/-- One flag, at the given sign and bit position. -/
def flag (n : ℕ) (x : ℝ) (i : ℕ) (s : Bool) : Bool :=
  (neg n x == s) && (mag n x).testBit i

def sign (s : Bool) : ℝ := if s then -1 else 1

/-- After both signs through the first `i` bits. -/
def slice (n : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  sign (neg n x) * (mag n x % 2 ^ i : ℕ) / 2 ^ n

/-- Pulse amount (if enabled). -/
def amount (s : Bool) (n i : ℕ) : ℝ :=
  sign s * 2 ^ i / 2 ^ n

lemma amount_coin (s : Bool) (h : i ≤ n) : amount s n i = CC.coin s (n - i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [amount, pow_add, div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero),
    CC.coin, Nat.add_sub_cancel_left]
  cases s
  · exact one_div _
  · change (-1) / _ = _
    rw [neg_div, one_div]
    rfl

lemma mag_eq_abs (h : DyadAt n x) : (mag n x : ℝ) = |x| * 2 ^ n := by
  rw [mag, Nat.cast_natAbs, Int.cast_abs, ← mul_eq_dint h, abs_mul,
    abs_of_pos (show 0 < (2 : ℝ) ^ n from pow_pos zero_lt_two _)]

lemma sign_mag (n x) : sign (neg n x) * (mag n x) = dint n x := by
  simp only [mag, Nat.cast_natAbs, Int.cast_abs, sign, neg, decide_eq_true_eq]
  split
  · rename_i h; rw [abs_of_neg (Int.cast_lt_zero.mpr h), neg_one_mul, neg_neg]
  · rename_i h; rw [abs_of_nonneg (Int.cast_nonneg (not_lt.mp h)), one_mul]

variable {s : Bool}

lemma flag_iff : flag n x i s = true ↔ neg n x = s ∧ (mag n x).testBit i := by
  rw [flag, Bool.and_eq_true, beq_iff_eq]

lemma flag_le (h : DyadAt n x) (hb : flag n x i s) : 2 ^ i / 2 ^ n ≤ |x| := by
  rw [div_le_iff₀ (pow_pos zero_lt_two _), ← mag_eq_abs h]
  have : 2 ^ i ≤ mag n x := Nat.ge_two_pow_of_testBit (flag_iff.mp hb).2
  exact_mod_cast this

lemma slice_zero (n x) : slice n x 0 = 0 := by
  rw [slice, pow_zero, Nat.mod_one, Nat.cast_zero, mul_zero, zero_div]

lemma slice_full (h : DyadAt n x) (hx : |x| * 2 ^ n < 2 ^ i) : slice n x i = x := by
  rw [← mag_eq_abs h] at hx
  have : mag n x < 2 ^ i := by exact_mod_cast hx
  rw [slice, Nat.mod_eq_of_lt this, sign_mag]
  exact (eq_dint_div h).symm

private lemma segment_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, a = t * b := by
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by est [hb, ha, hab]⟩
  · exact ⟨a / b, ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩, (div_mul_cancel₀ _ hb.ne').symm⟩

lemma slice_segment (h : DyadAt n x) (i : ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, slice n x i = t * x := by
  obtain ⟨t, ht, e⟩ := segment_aux (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.mod_le (mag n x) (2 ^ i)))
  refine ⟨t, ht, ?_⟩
  rw [slice, e, mul_left_comm, sign_mag, mul_div_assoc, ← eq_dint_div h]

lemma slice_add (n x i j) :
    slice n x (i + j) = slice n x i +
      amount (neg n x) n i * ((mag n x / 2 ^ i % 2 ^ j : ℕ) : ℝ) := by
  rw [slice, slice, amount, pow_add, Nat.mod_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_add, add_div, ← mul_assoc, div_mul_eq_mul_div]

lemma slice_succ (n x i) :
    slice n x (i + 1) = slice n x i +
      (if (mag n x).testBit i then amount (neg n x) n i else 0) := by
  rw [slice_add, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (mag n x / 2 ^ i) with h | h
  · rw [h, Nat.cast_zero, mul_zero]
    rfl
  · rw [h, Nat.cast_one, mul_one]
    rfl

/-- Which sign now (negative at odd steps). -/
def parity (j : ℕ) : Bool := decide (j % 2 = 1)

def onBit (n : ℕ) (x : ℝ) (j : ℕ) : Bool :=
  flag n x (j / 2) (parity j)

/-- Bits used through first `j` pulses of both signs, for the given sign. -/
def count (s : Bool) (j : ℕ) : ℕ := if s then j / 2 else (j + 1) / 2

/-- Sum after first `j` pulses (positive then negative for each bit). -/
def part (n : ℕ) (x : ℝ) (j : ℕ) := slice n x (count (neg n x) j)

lemma part_even (n x i) : part n x (2 * i) = slice n x i := by
  rw [part]
  congr 1
  rw [count]
  split <;> omega

lemma part_zero (n x) : part n x 0 = 0 := (part_even n x 0).trans (slice_zero ..)

lemma part_full (h : DyadAt n x) (hx : |x| ≤ 1) : part n x (2 * (n + 1)) = x := by
  rw [part_even]
  apply slice_full h
  rw [pow_succ]
  est [hx, pow_pos (show (0 : ℝ) < 2 from zero_lt_two) n]

lemma part_segment (h : DyadAt n x) (j : ℕ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, part n x j = t * x :=
  slice_segment h _

private lemma count_parity (j : ℕ) :
    count (parity j) (j + 1) = j / 2 + 1 ∧ count (parity j) j = j / 2 := by
  simp only [count, parity, decide_eq_true_eq]
  split <;> omega

private lemma count_ne (h : s ≠ parity j) :
    count s (j + 1) = count s j := by
  cases s <;> simp [count, parity] at * <;> omega

lemma part_succ (n x j) :
    part n x (j + 1) = part n x j +
      (if onBit n x j then amount (parity j) n (j / 2) else 0) := by
  rw [part, part, onBit]
  simp only [flag_iff]
  by_cases e : neg n x = parity j
  · rw [e, (count_parity j).1, (count_parity j).2, slice_succ, e]
    simp only [true_and]
  · rw [count_ne e, ite_eq_right (fun h => e h.1), add_zero]

lemma part_coin (n x j) (hj : j < 2 * (n + 1)) :
    part n x (j + 1) = part n x j +
      (if onBit n x j then CC.coin (parity j) (n - j / 2) else 0) := by
  rw [part_succ, amount_coin _ (show j / 2 ≤ n from by omega)]

lemma onBit_depth {t : ℕ} (h : DyadAt n x) (hx : |x| ≤ (2 ^ t)⁻¹) (hb : onBit n x j) :
    t ≤ n - j / 2 := by
  have hle := (flag_le h hb).trans hx
  rw [← one_div, div_le_div_iff₀ (pow_pos zero_lt_two _) (pow_pos zero_lt_two _),
    one_mul, ← pow_add] at hle
  have : j / 2 + t ≤ n := (pow_le_pow_iff_right₀ one_lt_two).mp hle
  omega

end Chip

end
section Computation

variable {α : Type*} {m : Mode} {C : Ctx α} {n j : α → ℕ} {x : α → ℝ}

/-- If we know a numerical answer is dyadic at a polynomially bounded depth,
we have exact rational computation too. No need to compute the depth itself. -/
lemma runsQ_of_dyadAt (hx : RunsR m C x) (pn : C.Poly n)
    (h : ∀ᶠ a in C.l, DyadAt (n a) (x a)) :
    RunsQ m C x := by
  obtain ⟨N, hN, pN, hn⟩ := Runs.poly_majorant (m := m) pn
  have h' : ∀ᶠ a in C.l, DyadAt (N a) (x a) :=
    (h.and hn).mono fun _ ⟨hx, hle⟩ => hx.mono hle.le
  have q : RunsQ m C (fun a => 2 ^ N a) := by nc
  have hd : Runs m C (fun a => dint (N a) (x a)) := by
    apply (hx.real_mul q.runsR).int_of_near
    refine (Guarded.const (show (0 : ℝ) < 1 / 2 from by est)).congr (h'.mono fun a ha => ?_)
    dsimp only
    rw [mul_eq_dint ha, sub_self, abs_zero, sub_zero]
  refine RunsQ.congr (x := fun a => (dint (N a) (x a) : ℝ) / 2 ^ N a) (by nc) ?_
  exact h'.mono fun _ ha => (eq_dint_div ha).symm

@[nc] lemma runs_dint (hn : Runs m C n) (pn : C.Poly n) (hx : RunsQ m C x) :
    Runs m C (fun a => dint (n a) (x a)) := by
  unfold dint
  nc

namespace Chip

@[nc] lemma runs_mag (hn : Runs m C n) (pn : C.Poly n) (hx : RunsQ m C x) :
    Runs m C (fun a => mag (n a) (x a)) := by
  unfold mag
  nc

@[nc] lemma runs_neg (hn : Runs m C n) (pn : C.Poly n) (hx : RunsQ m C x) :
    Runs m C (fun a => neg (n a) (x a)) := by
  unfold neg
  nc

@[nc] lemma runs_parity (hj : Runs m C j) :
    Runs m C (fun a => parity (j a)) := by
  unfold parity
  nc

@[nc] lemma runs_onBit (hn : Runs m C n) (pn : C.Poly n) (hx : RunsQ m C x) (hj : Runs m C j) :
    Runs m C (fun a => onBit (n a) (x a) (j a)) := by
  unfold onBit flag
  nc

@[nc] lemma runsQ_part (hn : Runs m C n) (pn : C.Poly n) (hx : RunsQ m C x) (hj : Runs m C j) :
    RunsQ m C (fun a => part (n a) (x a) (j a)) := by
  unfold part slice count sign
  nc

@[nc] lemma runsR_part (hn : Runs m C n) (pn : C.Poly n) (hx : RunsQ m C x) (hj : Runs m C j) :
    RunsR m C (fun a => part (n a) (x a) (j a)) :=
  (runsQ_part hn pn hx hj).runsR

end Chip
end Computation
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
