module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Pack
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Poly
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Module.BigOperators

/-!
# Packed polynomial arithmetic: coefficient representation

Signed digits at radix B = `base 1`. We store a sum of digits times place values,
modulo Bⁿ, using a natural number. Decoder (`coeff`): add a bias globally,
read an unsigned digit, subtract the bias.

We will do a lot of reasoning about packed arrays *represented* by an indexed
family of terms (position, weight), with no restriction on repetitions of
positions, and high terms automatically dropped. This relation is `Stores`
below. It's convenient to bound the ℓ¹ norm (`mass`) of such a representation
by B/4. `Stores.dot` will let us reason about polynomial evaluations using
these representations.

Also correctness of some bit tricks (absolute values, rounding), and
splitting/concatenating blocks.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker

open Finset
open Checks

variable {α β : Type*} {s t : Finset α} {n p q : ℕ}

/-- Decoded coefficient (shielded from accidental reduction). -/
irreducible_def coeff (n p i : ℕ) : ℤ :=
  (Pack.lane width i (p + repeatSlot n bias) : ℤ) - bias

/-- Store an array as a single number; terms at given positions, radix `base 1`. -/
def serial {R : Type*} [Semiring R] (s : Finset α) (c : α → R) (pos : α → ℕ) : R :=
  ∑ i ∈ s, c i * base (pos i)

def mass (s : Finset α) (c : α → ℤ) : ℕ := ∑ i ∈ s, (c i).natAbs

/-- Small-weight representation by a family of terms. -/
structure Stores (n p : ℕ) (s : Finset α) (c : α → ℤ) (pos : α → ℕ) : Prop where
  rep : p ≡ serial s c pos [ZMOD base n]
  small : mass s c ≤ productLimit

/-- Decoded ℓ¹ norm. -/
def weight (n p : ℕ) := mass (range n) (coeff n p)

/-! ## Place values -/

theorem width_pos : 0 < width := by decide
theorem bias_lt : bias < base 1 := by decide
theorem bias_twice : bias + bias = base 1 := by decide
theorem productLimit_lt : productLimit < bias := by decide

theorem base_pos (n : ℕ) : 0 < base n := Pack.base_pos _

theorem base_pow (n : ℕ) : base n = Pack.base width ^ n := Pack.base_mul ..

theorem base_zero : base 0 = 1 := rfl

theorem base_add (n m : ℕ) : base (n + m) = base n * base m := by
  rw [base_pow, pow_add, ← base_pow, ← base_pow]

theorem base_dvd (h : n ≤ p) : base n ∣ base p := by
  rw [base_pow, base_pow]
  exact pow_dvd_pow _ h

theorem base_mono (h : n ≤ p) : base n ≤ base p :=
  Nat.le_of_dvd (base_pos p) (base_dvd h)

theorem lo_mod (n p : ℕ) : lo n p = p % base n := Pack.and_mask ..

theorem lo_lt (n p : ℕ) : lo n p < base n :=
  lo_mod n p ▸ Nat.mod_lt _ (base_pos n)

theorem lo_modEq (n p : ℕ) : (lo n p : ℤ) ≡ p [ZMOD base n] := by
  rw [lo_mod]
  exact Int.natCast_modEq_iff.mpr (Nat.mod_mod ..)

theorem shift_left (n p : ℕ) : p ≪ₙ width *ₙ n = p * base n := by
  rw [base_pow]
  exact Pack.shiftLeft ..

theorem shift_right (n p : ℕ) : p ≫ₙ width *ₙ n = p / base n := by
  rw [base_pow]
  exact Pack.shiftRight ..

theorem repeatSlot_eq (n p : ℕ) : repeatSlot n p = Pack.rep width n p :=
  rfl

theorem repeatSlot_pack (n p : ℕ) : repeatSlot n p = Pack.pack width n (fun _ ↦ p) :=
  (repeatSlot_eq n p).trans (Pack.rep_eq width_pos ..)

theorem lane_repeatSlot {i : ℕ} (hp : p < base 1) (hi : i < n) :
    Pack.lane width i (repeatSlot n p) = p :=
  repeatSlot_eq n p ▸ Pack.lane_rep width_pos hp hi

theorem repeatSlot_lt (n : ℕ) (hp : p < base 1) : repeatSlot n p < base n := by
  rw [repeatSlot_eq, base_pow]
  exact Pack.rep_lt width_pos hp

/-! ## Representations -/

section
variable {R : Type*} [Semiring R] {c c' : α → R} {pos pos' : α → ℕ}

theorem serial_congr (hc : ∀ i ∈ s, c i = c' i)
    (hp : ∀ i ∈ s, c i ≠ 0 → pos i = pos' i) :
    serial s c pos = serial s c' pos' :=
  sum_congr rfl fun i hi ↦ by
    rw [← hc i hi]
    by_cases h : c i = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hp i hi h]

theorem serial_congr_pos (h : ∀ i ∈ s, pos i = pos' i) :
    serial s c pos = serial s c pos' :=
  serial_congr (fun _ _ ↦ rfl) (fun i hi _ ↦ h i hi)

theorem serial_add (s : Finset α) (c c' : α → R) (pos : α → ℕ) :
    serial s (fun i ↦ c i + c' i) pos = serial s c pos + serial s c' pos := by
  simp only [serial, add_mul, sum_add_distrib]

end

theorem serial_prod {R : Type*} [CommSemiring R] (s : Finset α) (t : Finset β)
    (c : α → R) (d : β → R) (u : α → ℕ) (v : β → ℕ) :
    serial s c u * serial t d v =
      serial (s ×ˢ t) (fun i ↦ c i.1 * d i.2) (fun i ↦ u i.1 + v i.2) := by
  simp only [serial, sum_product, sum_mul_sum, base_add, Nat.cast_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_mul_mul_comm ..

variable {c d : α → ℤ} {pos pos' : α → ℕ}

theorem mass_mono (h : ∀ i ∈ s, (c i).natAbs ≤ (d i).natAbs) : mass s c ≤ mass s d :=
  sum_le_sum h

theorem mass_mono_set (h : t ⊆ s) : mass t c ≤ mass s c :=
  sum_le_sum_of_subset h

theorem single_le_mass (c : α → ℤ) {i : α} (h : i ∈ s) : (c i).natAbs ≤ mass s c :=
  single_le_sum (f := fun j ↦ (c j).natAbs) (fun _ _ ↦ Nat.zero_le _) h

theorem sum_modEq {m : ℤ} (h : ∀ i ∈ s, c i ≡ d i [ZMOD m]) :
    ∑ i ∈ s, c i ≡ ∑ i ∈ s, d i [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (sum_sub_distrib (s := s) (f := d) (g := c) ▸
    dvd_sum fun i hi ↦ Int.modEq_iff_dvd.mp (h i hi))

theorem pack_serial (n : ℕ) (f : ℕ → ℕ) :
    Pack.pack width n f = serial (range n) f id :=
  sum_congr rfl fun i _ ↦ (congrArg (f i * ·) (base_pow i)).symm

/-- Serial plus a broadcast, as a pack of unsigned digits. -/
theorem serial_shift {f : ℕ → ℤ} {g : ℕ → ℕ} {a : ℕ}
    (h : ∀ i < n, f i + a = g i) :
    serial (range n) f id + repeatSlot n a = (Pack.pack width n g : ℤ) := by
  rw [repeatSlot_pack, pack_serial, pack_serial]
  simp only [serial, Nat.cast_sum, Nat.cast_mul, Nat.cast_id, id_eq]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi ↦ by rw [← add_mul, h i (mem_range.mp hi)]

/-- If the offset lanes are known, so is the signed representation. -/
theorem rep_of_shift {f : ℕ → ℤ} {a : ℕ}
    (h : ∀ i < n, f i + a = Pack.lane width i (p + repeatSlot n a)) :
    p ≡ serial (range n) f id [ZMOD base n] := by
  apply Int.ModEq.add_right_cancel' (repeatSlot n a)
  rw [serial_shift (g := fun i ↦ Pack.lane width i _) h, ← Nat.cast_add]
  apply Int.natCast_modEq_iff.mpr
  rw [base_pow]
  exact (Pack.pack_lane_modEq ..).symm

theorem coeff_add_bias (n p i : ℕ) :
    coeff n p i + bias = Pack.lane width i (p + repeatSlot n bias) := by
  rw [coeff_def, sub_add_cancel]

theorem rep_coeff (n p : ℕ) : p ≡ serial (range n) (coeff n p) id [ZMOD base n] :=
  rep_of_shift fun i _ ↦ coeff_add_bias n p i

/-- Conversely we can read the offset lanes in the absence of carries. -/
theorem lane_shift {f : ℕ → ℤ} {a : ℕ}
    (hr : p ≡ serial (range n) f id [ZMOD base n])
    (hb : ∀ i < n, 0 ≤ f i + a ∧ f i + a < base 1)
    {i} (hi : i < n) :
    (Pack.lane width i (p + repeatSlot n a) : ℤ) = f i + a := by
  let g j := (f j + a).toNat
  have cast (j) (hj : j < n) : f j + a = g j := (Int.toNat_of_nonneg (hb j hj).1).symm
  have small (j) (hj : j < n) : g j < Pack.base width :=
    Int.ofNat_lt.mp ((cast j hj).symm.trans_lt (hb j hj).2)
  rw [cast i hi, Pack.lane_pack_modEq small _ hi]
  rw [← base_pow, ← Int.natCast_modEq_iff, Nat.cast_add, ← serial_shift cast]
  exact hr.add_right _

theorem coeff_of_rep {f : ℕ → ℤ} (hr : p ≡ serial (range n) f id [ZMOD base n])
    (hb : ∀ i < n, (f i).natAbs < bias) {i} (hi : i < n) :
    coeff n p i = f i := by
  rw [coeff_def]
  rw [lane_shift hr _ hi, add_sub_cancel_right]
  intro j hj
  have := hb j hj
  have := bias_twice
  omega

theorem coeff_low (p : ℕ) (hn : 0 < n) :
    coeff n p 0 + bias = lo 1 (bias + p) := by
  rw [coeff_add_bias, Pack.lane_low, lo_mod]
  have h := lane_repeatSlot bias_lt hn
  rw [Pack.lane_low] at h
  exact congrArg (↑· : ℕ → ℤ) (show (p + repeatSlot n bias) % Pack.base width = _ from by
    rw [← Nat.add_mod_mod, h, add_comm]
    rfl)

/-! ### Decoding sparse representations -/

section
variable (n) (s : Finset α) (c : α → ℤ) (pos : α → ℕ)

/-- Gather terms by position for dense representation. -/
private def push (j : ℕ) : ℤ := ∑ i ∈ s, if j = pos i then c i else 0

private theorem push_dot {R : Type*} [AddCommGroup R] (f : ℕ → R) :
    ∑ j ∈ range n, push s c pos j • f j =
      ∑ i ∈ s, c i • if pos i < n then f (pos i) else 0 := by
  simp only [push, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_range, smul_ite, smul_zero]

private theorem push_mass : mass (range n) (push s c pos) ≤ mass s c := calc
  _ ≤ ∑ j ∈ range n, ∑ i ∈ s, (if j = pos i then c i else 0).natAbs :=
    sum_le_sum fun _ _ ↦ Int.natAbs_sum_le ..
  _ ≤ mass s c := by
    rw [sum_comm]
    refine sum_le_sum fun i _ ↦ ?_
    simp only [apply_ite Int.natAbs, Int.natAbs_zero, sum_ite_eq']
    split
    · exact le_rfl
    · exact Nat.zero_le _

private theorem push_rep :
    serial s c pos ≡ serial (range n) (push s c pos) id [ZMOD base n] := by
  change _ ≡ ∑ j ∈ range n, push s c pos j • (base j : ℤ) [ZMOD base n]
  rw [push_dot]
  refine sum_modEq fun i _ ↦ Int.ModEq.mul_left (c i) ?_
  split
  · exact .refl _
  · rename_i h
    exact Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr (base_dvd (not_lt.mp h)))

end

namespace Stores

private theorem decode (h : Stores n p s c pos) {j} (hj : j < n) :
    coeff n p j = push s c pos j :=
  coeff_of_rep (h.rep.trans (push_rep ..)) (fun _ hi ↦
    ((single_le_mass _ (mem_range.mpr hi)).trans ((push_mass ..).trans h.small)).trans_lt
      productLimit_lt) hj

theorem weight_le (h : Stores n p s c pos) : weight n p ≤ mass s c :=
  le_trans (mass_mono fun _ hi ↦ (congrArg Int.natAbs (h.decode (mem_range.mp hi))).le)
    (push_mass ..)

/-- Compute a linear combination of decoded coefficients via any representation.
This is the main abstraction that keeps the polynomial reasoning tractable. -/
theorem dot (h : Stores n p s c pos) {R : Type*} [AddCommGroup R] (f : ℕ → R) :
    ∑ j ∈ range n, coeff n p j • f j =
      ∑ i ∈ s, c i • if pos i < n then f (pos i) else 0 := by
  rw [← push_dot]
  exact sum_congr rfl fun _ hj ↦ by rw [h.decode (mem_range.mp hj)]

theorem modEq (h : Stores n p s c pos) (h' : (q : ℤ) ≡ p [ZMOD base n]) :
    Stores n q s c pos :=
  ⟨h'.trans h.rep, h.small⟩

theorem mask (h : Stores n p s c pos) : Stores n (lo n p) s c pos :=
  h.modEq (lo_modEq ..)

theorem congr (h : Stores n p s c pos) (hc : ∀ i ∈ s, c i = d i)
    (hp : ∀ i ∈ s, c i ≠ 0 → pos i = pos' i) :
    Stores n p s d pos' := by
  constructor
  · rw [← serial_congr hc hp]
    exact h.rep
  · exact le_trans (mass_mono fun i hi ↦ (congrArg Int.natAbs (hc i hi)).ge) h.small

theorem congr_pos (h : Stores n p s c pos) (hp : ∀ i ∈ s, pos i = pos' i) :
    Stores n p s c pos' :=
  h.congr (fun _ _ ↦ rfl) fun i hi _ ↦ hp i hi

end Stores

/-! ## Bit tricks -/

variable {k : ℕ}

private theorem and_high {x w : ℕ} (hx : x < 2 ^ w) (hk : k ≤ w) :
    x &&& (2 ^ w - 2 ^ k) = 2 ^ k * (x / 2 ^ k) := by
  have e : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [e] at hx ⊢
  rw [← Nat.mod_add_div (x &&& _) (2 ^ k), ← Nat.mul_sub_one,
    Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.div_lt_of_lt_mul hx),
    Nat.mul_mod_right, Nat.and_zero, zero_add]

private theorem high_lanes (n z : ℕ) (hk : k ≤ width) :
    z &&& repeatSlot n (base 1 - 2 ^ k) =
      2 ^ k * Pack.pack width n (fun i ↦ Pack.lane width i z / 2 ^ k) := by
  have h := Nat.sub_lt (base_pos 1) (Nat.two_pow_pos k)
  have lt : z &&& repeatSlot n (base 1 - 2 ^ k) < Pack.base width ^ n :=
    Nat.and_le_right.trans_lt ((repeatSlot_lt n h).trans_eq (base_pow n))
  rw [← Nat.mod_eq_of_lt lt, ← Pack.pack_lane, ← Pack.pack_mul]
  refine Pack.pack_congr fun i hi ↦ ?_
  rw [Pack.lane_and, lane_repeatSlot h hi]
  exact and_high (w := width) (x := Pack.lane width i z) (Pack.lane_lt width i z) hk

theorem tinySlots_bound (h : tinySlots n p) {i} (hi : i < n) :
    (coeff n p i).natAbs ≤ tiny := by
  let z := p + repeatSlot n tiny
  have h' : z &&& repeatSlot n (base 1 - 2 ^ 89) = 0 := Nat.eq_of_beq_eq_true h
  let f j : ℤ := Pack.lane width j z - (tiny : ℤ)
  have rep : p ≡ serial (range n) f id [ZMOD base n] :=
    rep_of_shift (a := tiny) fun _ _ ↦ sub_add_cancel ..
  have bound (j : ℕ) (hj : j < n) : (f j).natAbs ≤ tiny := by
    have g := congrArg (Pack.lane width j) h'
    rw [Pack.lane_zero, Pack.lane_and, lane_repeatSlot (by decide) hj] at g
    have d := and_high (x := Pack.lane width j z) (k := 89) (w := width)
      (Pack.lane_lt ..) (by decide)
    have dz := (mul_eq_zero.mp (d.symm.trans g)).resolve_left (by decide)
    have : 2 * tiny = 2 ^ 89 := by decide
    unfold f
    omega
  rw [coeff_of_rep rep (fun j hj ↦ (bound j hj).trans_lt (by decide)) hi]
  exact bound i hi

/-! ### Absolute values -/

private theorem xor_abs {x : ℕ} (hx : x < 2 ^ k * 2) :
    let u := 1 - x / 2 ^ k
    (x ^^^ (2 ^ k - u)) + u = ((x : ℤ) - (2 ^ k : ℕ)).natAbs := by
  dsimp only
  rcases lt_or_ge x (2 ^ k) with h | h
  · have xc : x ^^^ (2 ^ k - 1) = 2 ^ k - (x + 1) := by
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ h]
      rcases lt_or_ge i k with hi | hi
      · simp [hi]
      · have lt : x < 2 ^ i := h.trans_le (Nat.pow_le_pow_right (by decide) hi)
        simp [not_lt.mpr hi, Nat.testBit_lt_two_pow lt]
    rw [Nat.div_eq_of_lt h, Nat.sub_zero, xc]
    omega
  · have d : x / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e := Nat.mod_add_div x (2 ^ k)
    rw [d] at e
    rw [d, Nat.sub_self, Nat.sub_zero, ← Nat.mod_add_div (x ^^^ _) (2 ^ k),
      Nat.xor_mod_two_pow, Nat.xor_div_two_pow, d, Nat.div_self (Nat.two_pow_pos _),
      Nat.mod_self, Nat.xor_zero, Nat.xor_self]
    omega

private theorem pack_sub {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
    Pack.pack width n f - Pack.pack width n g =
      Pack.pack width n (fun i ↦ f i - g i) := by
  have e : Pack.pack width n (fun i ↦ f i - g i) + Pack.pack width n g =
      Pack.pack width n f :=
    (Pack.pack_add ..).symm.trans (Pack.pack_congr fun i hi ↦ Nat.sub_add_cancel (h i hi))
  rw [← e, Nat.add_sub_cancel]

private theorem pack_signs (n z : ℕ) :
    (repeatSlot n bias - (z &&& repeatSlot n bias)) >>> (width - 1) =
      Pack.pack width n (fun i ↦ 1 - Pack.lane width i z / bias) := by
  have mask : z &&& repeatSlot n bias =
      bias * Pack.pack width n (fun i ↦ Pack.lane width i z / bias) :=
    high_lanes (k := width - 1) n z (by decide)
  have top : repeatSlot n bias = bias * Pack.pack width n (fun _ ↦ 1) := by
    rw [← Pack.pack_mul, mul_one, repeatSlot_pack]
  have hb i : Pack.lane width i z / bias ≤ 1 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Pack.lane_lt width i z))
  rw [Nat.shiftRight_eq_div_pow, mask, top, ← Nat.mul_sub,
    pack_sub (fun i _ ↦ hb i)]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < bias)

theorem coeff_bound (n p i : ℕ) : (coeff n p i).natAbs ≤ bias := by
  have h : Pack.lane width i (p + repeatSlot n bias) < bias + bias :=
    Pack.lane_lt width i _
  rw [coeff_def]
  omega

/-- Absolute value of every coefficient, packed as unsigned slots. -/
theorem absSlots_serial (n p : ℕ) :
    absSlots n p = serial (range n) (fun i ↦ (coeff n p i).natAbs) id := by
  let top := repeatSlot n bias
  let z := p + top
  let u i := 1 - Pack.lane width i z / bias
  let U := (top - (z &&& top)) >>> (width - 1)
  have hU : U = Pack.pack width n u := pack_signs n z
  change lo n ((z ^^^ (top - U)) + U) = _
  have sub : top - U = Pack.pack width n (fun i ↦ bias - u i) := by
    rw [hU]
    rw [show top = _ from repeatSlot_pack n bias]
    exact pack_sub fun _ _ ↦ (Nat.sub_le ..).trans (by decide)
  rw [sub, hU, ← pack_serial, lo_mod, base_pow,
    ((Pack.pack_lane_modEq width n (_ ^^^ _)).symm.add_right _), ← Pack.pack_add]
  have e (i) (hi : i < n) :
      Pack.lane width i (z ^^^ Pack.pack width n (fun j ↦ bias - u j)) + u i =
      (coeff n p i).natAbs := by
    rw [Pack.lane_xor, Pack.lane_pack (w := width)
      (fun _ _ ↦ (Nat.sub_le ..).trans_lt bias_lt) hi]
    rw [coeff_def]
    exact xor_abs (k := width - 1) (x := Pack.lane width i z) (Pack.lane_lt ..)
  rw [Pack.pack_congr e]
  exact Nat.mod_eq_of_lt (Pack.pack_lt fun _ _ ↦ (coeff_bound ..).trans_lt bias_lt)

theorem serial_sum {f : α → ℕ} (pos : α → ℕ) (h : ∑ i ∈ s, f i ≤ productLimit) :
    serial s f pos % mask 1 = ∑ i ∈ s, f i := by
  have g : serial s f pos ≡ ∑ i ∈ s, f i [MOD mask 1] := by
    rw [← Int.natCast_modEq_iff, serial, Nat.cast_sum, Nat.cast_sum]
    refine sum_modEq fun i _ ↦ Int.natCast_modEq_iff.mpr ?_
    have hb : Pack.base width ≡ 1 [MOD mask 1] := by decide
    have e := (hb.pow (pos i)).mul_left (f i)
    rwa [one_pow, mul_one, ← base_pow] at e
  exact Eq.trans g (Nat.mod_eq_of_lt (h.trans_lt (by decide)))

theorem normSlots_eq (h : weight n p ≤ productLimit) : normSlots n p = weight n p := by
  rw [normSlots, absSlots_serial]
  exact serial_sum _ h

/-! ### Rounding -/

/-- If `y` is nearest to `x/d` (d positive, even), then `|y| ≤ 2*|x|/d`. -/
private theorem rounded_bound {x y : ℤ} {d r : ℕ} (hd : 2 * r = d)
    (h : ((d : ℤ) * y - x).natAbs ≤ r) :
    d * y.natAbs ≤ 2 * x.natAbs := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h₁ := Int.natAbs_add_le ((d : ℤ) * y - x) x
  rw [sub_add_cancel, Int.natAbs_mul, Int.natAbs_natCast] at h₁
  have h₂ := Nat.mul_le_mul_left d (show 1 ≤ y.natAbs by omega)
  omega

private theorem rounded_error {x : ℤ} {d r b z : ℕ} (hd : 2 * r = d) (hd' : 0 < d)
    (hb : d ∣ b) (hz : (z : ℤ) = x + (↑(b + r) : ℤ)) :
    ((d : ℤ) * ((↑(z / d) : ℤ) - ↑(b / d)) - x).natAbs ≤ r := by
  rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hb]
  have := Nat.mod_add_div z d
  have := Nat.mod_lt z hd'
  omega

theorem twice_half (hk : 0 < k) : 2 * 2 ^ (k - 1) = 2 ^ k := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private theorem shifted_bound {x : ℤ} {r : ℕ}
    (hx : x.natAbs ≤ productLimit) (hr : r ≤ scale) :
    0 ≤ x + (↑(bias + r) : ℤ) ∧ x + (↑(bias + r) : ℤ) < base 1 := by
  have : productLimit + (bias + scale) < base 1 := by decide
  have := productLimit_lt
  omega

theorem roundSlots_error (hk : 0 < k) (hk' : k ≤ prec)
    (h : weight n p ≤ productLimit) {j} (hj : j < n) :
    ((↑(2 ^ k : ℕ) : ℤ) * coeff n (roundSlots n k p) j - coeff n p j).natAbs ≤ 2 ^ (k - 1) := by
  let d := 2 ^ k
  let z := p + repeatSlot n (bias + 2 ^ (k - 1))
  let g i := Pack.lane width i z / d
  let f i : ℤ := g i - (↑(bias / d) : ℤ)
  have hk'' : k ≤ width - 1 := hk'.trans (by decide)
  have rep : roundSlots n k p ≡ serial (range n) f id [ZMOD base n] := by
    let y := z &&& repeatSlot n (base 1 - d)
    change (↑((y >>> k) + (base n - repeatSlot n (bias >>> k))) : ℤ) ≡ _ [ZMOD base n]
    have hy : y = d * Pack.pack width n g :=
      high_lanes n z (hk''.trans (by decide))
    have lb := repeatSlot_lt n ((Nat.div_le_self bias d).trans_lt bias_lt)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hy,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    apply Int.ModEq.add_right_cancel' (repeatSlot n (bias / d))
    rw [← Nat.cast_add, add_assoc, Nat.sub_add_cancel lb.le,
      serial_shift (g := g) (fun _ _ ↦ sub_add_cancel ..)]
    exact Int.natCast_modEq_iff.mpr (Nat.add_mod_right ..)
  have bound (i) (hi : i < n) : (coeff n p i).natAbs ≤ productLimit :=
    (single_le_mass _ (mem_range.mpr hi)).trans h
  have err (i) (hi : i < n) : ((d : ℤ) * f i - coeff n p i).natAbs ≤ 2 ^ (k - 1) := by
    apply rounded_error (z := Pack.lane width i z) (twice_half hk) (Nat.two_pow_pos _)
      (pow_dvd_pow 2 hk'')
    refine lane_shift (rep_coeff n p) ?_ hi
    intro j hj
    have half : 2 ^ (k - 1) ≤ scale :=
      Nat.pow_le_pow_right (by decide) ((Nat.sub_le ..).trans hk')
    exact shifted_bound (bound j hj) half
  have hd : 2 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [coeff_of_rep rep _ hj]
  · exact err j hj
  · intro i hi
    have h₁ := rounded_bound (twice_half hk) (err i hi)
    have h₂ := Nat.mul_le_mul_right (f i).natAbs hd
    exact lt_of_le_of_lt (Nat.le_of_mul_le_mul_left (h₂.trans h₁) (by decide))
      ((bound i hi).trans_lt productLimit_lt)

theorem roundSlots_weight (hk : 0 < k) (hk' : k ≤ prec) (h : weight n p ≤ productLimit) :
    2 ^ k * weight n (roundSlots n k p) ≤ 2 * weight n p := by
  simp only [weight, mass, mul_sum]
  exact sum_le_sum fun _ hi ↦ rounded_bound (twice_half hk)
    (roundSlots_error hk hk' h (mem_range.mp hi))

/-! ## Signed blocks

Concatenation (`catBlocks`) and splitting (`lo`, `hi`). The low block has
a small centered lift.
-/

theorem serial_small_nat {f : α → ℕ} (h : ∑ i ∈ s, f i ≤ productLimit)
    (hp : ∀ i ∈ s, f i ≠ 0 → pos i < n) :
    4 * serial s f pos ≤ base n := by
  apply le_of_mul_le_mul_left _ (show 0 < productLimit by decide)
  rw [← mul_assoc, show productLimit * 4 = base 1 by decide]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [serial, mul_sum, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [Nat.cast_id, mul_left_comm, mul_comm (base 1), ← base_add]
  by_cases e : f i = 0
  · rw [e, zero_mul, zero_mul]
  · exact Nat.mul_le_mul_left _ (base_mono (hp i hi e))

theorem serial_small (h : mass s c ≤ productLimit)
    (hp : ∀ i ∈ s, c i ≠ 0 → pos i < n) :
    4 * (serial s c pos).natAbs ≤ base n := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (serial_small_nat h (pos := pos)
    fun i hi ne ↦ hp i hi (Int.natAbs_ne_zero.mp ne))
  refine (Int.natAbs_sum_le ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_id]

theorem mid_eq (n : ℕ) : mid n = base n / 2 := Nat.shiftRight_eq_div_pow ..

variable {m : ℕ} {x y : ℤ}

private theorem centered_lo (h : p ≡ x [ZMOD base n]) (hs : 4 * x.natAbs ≤ base n) :
    (lo n (p + mid n) : ℤ) = x + mid n := by
  have := base_pos n
  have := mid_eq n
  rw [lo_mod, Int.natCast_emod, Nat.cast_add]
  exact Eq.trans (h.add_right _) (Int.emod_eq_of_lt (by omega) (by omega))

/-- Two adjacent blocks can be recovered separately if the low one is small. -/
theorem block_split (h : p ≡ x + (base n : ℤ) * y [ZMOD base (n + m)])
    (hs : 4 * x.natAbs ≤ base n) :
    lo n p ≡ x [ZMOD base n] ∧ hi n p ≡ y [ZMOD base m] := by
  rw [base_add, Nat.cast_mul] at h
  have hl : p ≡ x [ZMOD base n] :=
    (h.of_dvd (dvd_mul_right ..)).trans (Int.add_mul_emod_self_left ..)
  refine ⟨(lo_modEq ..).trans hl, ?_⟩
  have e : lo n (p + mid n) + base n * hi n p = p + mid n := by
    rw [lo_mod, hi, shift_right]
    exact Nat.mod_add_div ..
  have e' := congrArg (↑· : ℕ → ℤ) e
  rw [Nat.cast_add, centered_lo hl hs, Nat.cast_mul, Nat.cast_add, add_right_comm] at e'
  rw [← add_right_cancel e'] at h
  exact Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (base_pos n).ne')
    (Int.ModEq.add_left_cancel' x h)

theorem block_cat (hx : p ≡ x [ZMOD base n]) (hy : q ≡ y [ZMOD base m])
    (hs : 4 * x.natAbs ≤ base n) :
    catBlocks n m p q ≡ x + (base n : ℤ) * y [ZMOD base (n + m)] := by
  have e : (catBlocks n m p q : ℤ) = x + (base n : ℤ) * q + base (n + m) := by
    have le : mid n ≤ base (n + m) :=
      le_trans ((mid_eq n).trans_le (Nat.div_le_self ..)) (base_mono (Nat.le_add_right ..))
    rw [catBlocks, shift_left]
    change (↑(lo n (p + mid n) + q * base n + (base (n + m) - mid n)) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_add, centered_lo hx hs, Nat.cast_sub le, Nat.cast_mul,
      add_right_comm x, add_assoc, add_sub_cancel, mul_comm (q : ℤ)]
  rw [e]
  refine Int.ModEq.trans (Int.add_emod_right ..) ?_
  rw [base_add, Nat.cast_mul]
  exact hy.mul_left'.add_left x

theorem serial_split {R : Type*} [CommSemiring R] {r : α → R}
    (P : α → Prop) [DecidablePred P]
    (h : ∀ i ∈ s, ¬P i → pos i = n + pos' i) :
    serial s r pos =
      serial {i ∈ s | P i} r pos + base n * serial {i ∈ s | ¬P i} r pos' := by
  unfold serial
  rw [← sum_filter_add_sum_filter_not s P, mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi ↦ ?_)
  obtain ⟨hi, np⟩ := mem_filter.mp hi
  rw [h i hi np, base_add, Nat.cast_mul, mul_left_comm]

/-- Split a pack of unsigned digits, partitioning a representation. -/
theorem split_nat {f : α → ℕ} (hs : ∑ i ∈ s, f i ≤ productLimit)
    (P : α → Prop) [DecidablePred P]
    (hl : ∀ i ∈ s, P i → pos i < n)
    (hr : ∀ i ∈ s, ¬P i → pos i = n + pos' i) :
    lo n (serial s f pos) = serial {i ∈ s | P i} f pos ∧
    serial s f pos ≫ₙ width *ₙ n = serial {i ∈ s | ¬P i} f pos' := by
  have lt : serial {i ∈ s | P i} f pos < base n := by
    have h := serial_small_nat ((sum_le_sum_of_subset (filter_subset P s)).trans hs)
      (fun i hi _ ↦ hl i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    exact (show ∀ a b : ℕ, 4 * a ≤ b → 0 < b → a < b by omega) _ _ h (base_pos n)
  rw [serial_split P hr, lo_mod, Nat.cast_id, Nat.add_mul_mod_self_left, shift_right,
    Nat.add_mul_div_left _ _ (base_pos n), Nat.div_eq_of_lt lt, zero_add]
  exact ⟨Nat.mod_eq_of_lt lt, rfl⟩

namespace Stores

theorem pad (h : Stores n p s c pos) (m : ℕ) (hp : ∀ i ∈ s, c i ≠ 0 → pos i < n) :
    Stores (n + m) (catBlocks n m p 0) s c pos := by
  have h' := block_cat (m := m) (q := 0) h.rep (.refl _) (serial_small h.small hp)
  rw [Nat.cast_zero, mul_zero, add_zero] at h'
  exact ⟨h', h.small⟩

theorem truncate (h : Stores n p s c pos) (le : m ≤ n) :
    Stores m (lo m p) s c pos :=
  Stores.mask ⟨h.rep.of_dvd (Int.natCast_dvd_natCast.mpr (base_dvd le)), h.small⟩

theorem neg (h : Stores n p s c pos) :
    Stores n (negBlock n p) s (fun i ↦ -c i) pos := by
  constructor
  · rw [negBlock, Nat.sub_eq, Nat.cast_sub (lo_lt ..).le]
    have e : serial s (fun i ↦ -c i) pos = 0 - serial s c pos := by
      simp only [serial, neg_mul, sum_neg_distrib, zero_sub]
    rw [e]
    exact (Int.modEq_zero_iff_dvd.mpr (dvd_refl _)).sub h.mask.rep
  · exact le_trans (mass_mono fun _ _ ↦ (Int.natAbs_neg _).le) h.small

theorem restrict (h : Stores n p s c pos) (ht : t ⊆ s)
    (high : ∀ i ∈ s, i ∉ t → n ≤ pos i) :
    Stores n p t c pos := by
  refine ⟨h.rep.trans ?_, (mass_mono_set ht).trans h.small⟩
  classical
  have dvd : (base n : ℤ) ∣ serial (s \ t) c pos :=
    dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
      (Int.natCast_dvd_natCast.mpr (base_dvd (high i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2))) _
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, serial, serial, ← sum_sdiff_eq_sub ht]
  exact dvd

theorem extend (h : Stores n p t c pos) (ht : t ⊆ s)
    (zero : ∀ i ∈ s, i ∉ t → c i = 0) :
    Stores n p s c pos := by
  have r : serial t c pos = serial s c pos :=
    sum_subset ht fun i hi ne ↦ by rw [zero i hi ne, zero_mul]
  have m : mass t c = mass s c :=
    sum_subset ht fun i hi ne ↦ by rw [zero i hi ne, Int.natAbs_zero]
  constructor
  · rw [← r]
    exact h.rep
  · exact m.symm.trans_le h.small

end Stores

/-! ### Grouping slots into rows -/

/-- Position in a row-major layout with row length `w`. -/
def slot (w col row : ℕ) := col + w * row

theorem slot_zero (w a : ℕ) : slot w a 0 = a := by rw [slot, mul_zero, add_zero]

theorem slot_lt {w a b : ℕ} (ha : a < w) (hb : b < n) :
    slot w a b < w * n := calc
  a + w * b < w + w * b := Nat.add_lt_add_right ha _
  _ = w * (b + 1) := by rw [mul_add, mul_one, add_comm]
  _ ≤ w * n := Nat.mul_le_mul_left w hb

theorem slot_shift (w a : ℕ) {b} (h : n ≤ b) :
    slot w a b = w * n + slot w a (b - n) := by
  rw [slot, slot, add_left_comm (w * n), ← mul_add, Nat.add_sub_cancel' h]

def grid (w : ℕ) (col row : α → ℕ) (i : α) := slot w (col i) (row i)

variable {w : ℕ} {col row : α → ℕ}

private theorem row_split (s : Finset α) (c : α → ℤ) (w : ℕ) (col row : α → ℕ) (n : ℕ) :
    serial s c (grid w col row) =
      serial {i ∈ s | row i < n} c (grid w col row) +
      base (w * n) * serial {i ∈ s | ¬row i < n} c (grid w col (fun i ↦ row i - n)) :=
  serial_split _ fun _ _ hi ↦ slot_shift _ _ (not_lt.mp hi)

namespace Stores

/-- Partition rows at the given cutoff. -/
theorem splitRows (h : Stores (w * (n + m)) p s c (grid w col row))
    (hc : ∀ i ∈ s, col i < w) :
    Stores (w * n) (lo (w * n) p) {i ∈ s | row i < n} c (grid w col row) ∧
    Stores (w * m) (hi (w * n) p) {i ∈ s | ¬row i < n} c
      (grid w col (fun i ↦ row i - n)) := by
  have hl := (mass_mono_set (filter_subset (fun i ↦ row i < n) s)).trans h.small
  have hr := (mass_mono_set (filter_subset (fun i ↦ ¬row i < n) s)).trans h.small
  have rep := h.rep
  rw [row_split _ _ _ _ _ n, mul_add] at rep
  obtain ⟨a, b⟩ := block_split rep (serial_small hl fun i hi _ ↦
    slot_lt (hc i (mem_filter.mp hi).1) (mem_filter.mp hi).2)
  exact ⟨⟨a, hl⟩, b, hr⟩

theorem catRows
    (hl : Stores (w * n) p {i ∈ s | row i < n} c (grid w col row))
    (hr : Stores (w * m) q {i ∈ s | ¬row i < n} c (grid w col (fun i ↦ row i - n)))
    (hs : mass s c ≤ productLimit)
    (hc : ∀ i ∈ s, c i ≠ 0 → col i < w) :
    Stores (w * (n + m)) (catStride w n m p q) s c (grid w col row) := by
  refine ⟨?_, hs⟩
  rw [row_split _ _ _ _ _ n, mul_add]
  exact block_cat hl.rep hr.rep (serial_small hl.small fun i hi ne ↦
    slot_lt (hc i (mem_filter.mp hi).1 ne) (mem_filter.mp hi).2)

theorem oneRow (hr : ∀ i ∈ s, row i = 0) :
    Stores (w * 1) p s c (grid w col row) ↔ Stores w p s c col := by
  rw [mul_one]
  have e (i) (hi : i ∈ s) : grid w col row i = col i := by rw [grid, hr i hi, slot_zero]
  exact ⟨fun h ↦ h.congr_pos e, fun h ↦ h.congr_pos fun i hi ↦ (e i hi).symm⟩

end Stores

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker
