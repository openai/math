module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Codec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Grid
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Discrete
import OAI.MathematicalPhysics.NewtonianGravity.One.Order
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC

/-!
# Discrete processing interface

Definitions and basic tape and grid facts for the processor permutation
(Paper I §O). See `DiscreteTheorem` and intermediate `CompileTheorem`.
-/

noncomputable section

/-!
## Reversible tape operations

For Paper I §O. This layer separates the circuit proof (showing the availability
of a basic reversible operation) from the numerical geometry proof (achieving
desired transformations by finitely many uses of this operation).

A tape here is an integer of bounded bit length. Work on *families* in a computation
context `S : Late κ α`. Think of `α` as scenarios, with `S` already giving access
to read-only operands. In each scenario, the operation acts on a single field `f`
of the tape by

`x ↦ v ± x`

in two's-complement modular arithmetic. The field boundaries must be `Free`; the
choice of `v` and sign must be `Free` given also all the tape bits outside the field.

`Device` is the interface: such reversible operations always preserve attainability.
It is up to a backend to provide an inhabitant whose attainable tapes have the
concrete reversible circuit interpretation.

We also collect here the simple bit-level calculations, e.g., the operation can
be done by toggling bits from high to low, since the xor at each position depends,
within the field, only on *lower* input bits.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor
open NC Filter

/-- A contiguous bit field, indexed starting from the low bits. -/
structure Slot where
  start : ℕ
  len : ℕ

namespace Slot

variable (f : Slot)

def stop : ℕ := f.start + f.len

def word (x : ℕ) : BitVec f.len :=
  BitVec.ofNat _ (x / 2 ^ f.start)

/-- Signed value of a field. -/
def read (x : ℕ) : ℤ := (f.word x).toInt

/-- Write, keeping the low bits below the field and high bits above it. -/
def put (x : ℕ) (v : ℤ) : ℕ :=
  2 ^ f.start * (2 ^ f.len * (x / 2 ^ f.stop) + (BitVec.ofInt f.len v).toNat) + x % 2 ^ f.start

/-- `x ↦ v ± x` within this field. -/
def shift (x : ℕ) (b : Bool) (v : ℤ) : ℕ :=
  f.put x (bif b then v - f.read x else v + f.read x)

def range : Set ℕ := Set.Ico f.start f.stop

lemma mem_range {i} : i ∈ f.range ↔ f.start ≤ i ∧ i < f.start + f.len := Iff.rfl

lemma start_add_mem {i} (hi : i < f.len) : f.start + i ∈ f.range :=
  ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

lemma word_bit (x) {i} (hi : i < f.len) :
    (f.word x).getLsbD i = x.testBit (f.start + i) := by
  rw [word, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow,
    Nat.add_comm]

lemma word_congr {x y} (h : ∀ i ∈ f.range, x.testBit i = y.testBit i) :
    f.word x = f.word y := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [f.word_bit _ hi, f.word_bit _ hi, h _ (f.start_add_mem hi)]

lemma read_congr {x y} (h : ∀ i ∈ f.range, x.testBit i = y.testBit i) :
    f.read x = f.read y :=
  congrArg BitVec.toInt (f.word_congr h)

lemma testBit_put_out (x v) {i} (hi : i ∉ f.range) :
    (f.put x v).testBit i = x.testBit i := by
  rw [put, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · next h => rw [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
  · rw [mem_range] at hi
    rw [Nat.testBit_two_pow_mul_add _ (BitVec.isLt _),
      ite_eq_right (by omega), Nat.testBit_div_two_pow, stop,
      show i - f.start - f.len + (f.start + f.len) = i by omega]

lemma testBit_put_in (x v) {i} (hi : i < f.len) :
    (f.put x v).testBit (f.start + i) = (BitVec.ofInt f.len v).getLsbD i := by
  rw [put, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.testBit_two_pow_mul_add _ (BitVec.isLt _),
    ite_eq_left hi]
  rfl

lemma word_put (x v) : f.word (f.put x v) = BitVec.ofInt _ v := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [f.word_bit _ hi, f.testBit_put_in _ _ hi]

lemma size_put {x w} (hx : x.size ≤ w) (hf : f.stop ≤ w) (v) :
    (f.put x v).size ≤ w := by
  refine Nat.size_le.mpr (Nat.lt_pow_two_of_testBit _ fun i hi => ?_)
  rw [f.testBit_put_out _ _ (fun h => h.2.not_ge (hf.trans hi))]
  exact testBit_of_size_le (hx.trans hi)

lemma read_put_disjoint {g : Slot} (h : Disjoint f.range g.range) (x v) :
    f.read (g.put x v) = f.read x :=
  f.read_congr fun _ hi => g.testBit_put_out _ _ (Set.disjoint_left.mp h hi)

lemma put_congr {x y} (h : ∀ i ∉ f.range, x.testBit i = y.testBit i) (v) :
    f.put x v = f.put y v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i ∈ f.range
  · rw [mem_range] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.1
    have hj : j < f.len := Nat.lt_of_add_lt_add_left hi.2
    rw [f.testBit_put_in _ _ hj, f.testBit_put_in _ _ hj]
  · rw [f.testBit_put_out _ _ hi, f.testBit_put_out _ _ hi, h _ hi]

end Slot

/-- Fits signed width. -/
def Fits (n : ℕ) (v : ℤ) : Prop :=
  -(2 ^ n) ≤ 2 * v ∧ 2 * v < 2 ^ n

lemma fits_word {n} (x : BitVec n) : Fits n x.toInt :=
  ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt⟩

lemma Fits.toInt {n v} (h : Fits n v) : (BitVec.ofInt n v).toInt = v := by
  rcases n with _ | n
  · rw [BitVec.toInt_zero_length]; unfold Fits at h; omega
  · rw [Fits, pow_succ] at h
    apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos _)
    all_goals rw [Nat.succ_sub_one]; omega

lemma Fits.mono {m n v} (h : Fits m v) (hm : m ≤ n) : Fits n v :=
  have e : (2:ℤ)^m ≤ 2^n := pow_le_pow_right₀ one_le_two hm
  ⟨(neg_le_neg e).trans h.1, h.2.trans_le e⟩

namespace Slot

variable (f : Slot)

lemma fits_read (x) : Fits f.len (f.read x) := fits_word _

lemma read_put {v} (h : Fits f.len v) (x) : f.read (f.put x v) = v := by
  rw [read, word_put, h.toInt]

section

variable {w : ℕ}

/-- The carry into a bit uses only lower bits. -/
private lemma carry_congr {x y : BitVec w} (z : BitVec w) (i)
    (h : ∀ j < i, x.getLsbD j = y.getLsbD j) :
    BitVec.carry i x z false = BitVec.carry i y z false := by
  induction i with
  | zero => rw [BitVec.carry_zero, BitVec.carry_zero]
  | succ i ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ, h i (Nat.lt_succ_self _),
      ih fun _ hj => h _ (Nat.lt_succ_of_lt hj)]

private lemma xor_add_congr {x y : BitVec w} (z : BitVec w) {i} (hi : i < w)
    (h : ∀ j < i, x.getLsbD j = y.getLsbD j) :
    (x.getLsbD i ^^ (x + z).getLsbD i) = (y.getLsbD i ^^ (y + z).getLsbD i) := by
  rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add hi, carry_congr _ _ h]
  simp only [← Bool.xor_assoc, Bool.xor_self]

private lemma xor_neg_congr {x y : BitVec w} (z : BitVec w) {i} (hi : i < w)
    (h : ∀ j < i, x.getLsbD j = y.getLsbD j) :
    (x.getLsbD i ^^ (-x + z).getLsbD i) = (y.getLsbD i ^^ (-y + z).getLsbD i) := by
  have h' : ∀ j < i, (~~~x).getLsbD j = (~~~y).getLsbD j := by
    intro j hj
    rw [BitVec.getLsbD_not, BitVec.getLsbD_not, h _ hj]
  have e := xor_add_congr (1#w + z) hi h'
  rw [← BitVec.add_assoc, ← BitVec.neg_eq_not_add, ← BitVec.add_assoc, ← BitVec.neg_eq_not_add,
    BitVec.getLsbD_not, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, Bool.true_and] at e
  simpa using congrArg not e

end

/-- The xor control needn't read the target bit. -/
lemma xor_shift {x y : ℕ} (b v) {i}
    (h : ∀ j < i, x.testBit j = y.testBit j) :
    (x.testBit i ^^ (f.shift x b v).testBit i) = (y.testBit i ^^ (f.shift y b v).testBit i) := by
  unfold shift
  by_cases hi : i ∈ f.range
  · rw [mem_range] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.1
    have hj : j < f.len := Nat.lt_of_add_lt_add_left hi.2
    rw [f.testBit_put_in _ _ hj, f.testBit_put_in _ _ hj,
      ← f.word_bit _ hj, ← f.word_bit _ hj]
    have hw : ∀ k < j, (f.word x).getLsbD k = (f.word y).getLsbD k := fun k hk => by
      rw [f.word_bit _ (hk.trans hj), f.word_bit _ (hk.trans hj)]
      exact h _ (Nat.add_lt_add_left hk _)
    cases b
    · rw [Bool.cond_false, Bool.cond_false, add_comm v, add_comm v]
      simp only [BitVec.ofInt_add, read, BitVec.ofInt_toInt]
      exact xor_add_congr _ hj hw
    · rw [Bool.cond_true, Bool.cond_true, sub_eq_add_neg, sub_eq_add_neg, add_comm v, add_comm v]
      simp only [BitVec.ofInt_add, BitVec.ofInt_neg, read, BitVec.ofInt_toInt]
      exact xor_neg_congr _ hj hw
  · rw [f.testBit_put_out _ _ hi, f.testBit_put_out _ _ hi, Bool.xor_self, Bool.xor_self]

lemma read_eq_iff (x) {v} (h : Fits f.len v) :
    f.read x = v ↔
      ∀ i < f.len, x.testBit (f.start + i) = (BitVec.ofInt f.len v).getLsbD i := by
  constructor
  · rintro rfl i hi
    rw [read, BitVec.ofInt_toInt, f.word_bit _ hi]
  · intro hi
    have e : f.word x = BitVec.ofInt _ v :=
      BitVec.eq_of_getLsbD_eq fun _ hj => (f.word_bit _ hj).trans (hi _ hj)
    rw [read, e, h.toInt]

lemma msb {w : ℕ} (x : BitVec w) : x.msb = decide (x.toInt < 0) := by
  cases h : x.msb
  · rw [decide_eq_false (BitVec.toInt_nonneg_of_msb_false h).not_gt]
  · rw [decide_eq_true (BitVec.toInt_neg_of_msb_true h)]

lemma sign_bit (x) (h : 0 < f.len) :
    x.testBit (f.stop - 1) = decide (f.read x < 0) := by
  rw [read, ← msb, BitVec.msb, BitVec.getMsbD]
  rw [decide_eq_true h, Bool.true_and, Nat.sub_zero, f.word_bit _ (by omega),
    stop, Nat.add_sub_assoc h]

end Slot

lemma Fits.bit {w v} (h : Fits w v) {b j : ℕ} (hj : j < b) :
    (BitVec.ofInt b v).getLsbD j =
      if j < w then (BitVec.ofInt w v).getLsbD j else decide (v < 0) := by
  have e : BitVec.ofInt b v = (BitVec.ofInt w v).signExtend b := by
    rw [BitVec.signExtend, h.toInt]
  rw [e, BitVec.getLsbD_signExtend, decide_eq_true hj, Bool.true_and, Slot.msb, h.toInt]

/-- High-bits pad (sign copies). -/
def fill (n : ℕ) (v : ℤ) : ℤ := (BitVec.fill n (decide (v < 0))).toInt

lemma fits_fill (n v) : Fits n (fill n v) := fits_word _

lemma fill_eq (n v) : fill n v = if v < 0 ∧ 0 < n then -1 else 0 := by
  simp only [fill, BitVec.fill_toInt, Bool.and_eq_true, decide_eq_true_eq]

lemma Slot.read_split (s m n x : ℕ) {v : ℤ} (h : Fits m v) :
    (Slot.mk s (m+n)).read x = v ↔
      (Slot.mk s m).read x = v ∧ (Slot.mk (s+m) n).read x = fill n v := by
  rw [Slot.read_eq_iff _ _ (h.mono (Nat.le_add_right ..)),
    Slot.read_eq_iff _ _ h, Slot.read_eq_iff _ _ (fits_fill ..)]
  dsimp only
  rw [fill, BitVec.ofInt_toInt]
  constructor
  · intro H
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i < m+n := hi.trans_le (Nat.le_add_right ..)
      rw [H _ hi', h.bit hi', ite_eq_left hi]
    · have hi' := Nat.add_lt_add_left hi m
      rw [Nat.add_assoc, H _ hi', h.bit hi',
        ite_eq_right (by omega), BitVec.getLsbD_fill, decide_eq_true hi, Bool.and_true]
  · rintro ⟨a, b⟩ i hi
    rw [h.bit hi]
    split
    · exact a _ ‹_›
    · rename_i hi'
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi')
      have hin : i < n := Nat.lt_of_add_lt_add_left hi
      rw [← Nat.add_assoc, b _ hin, BitVec.getLsbD_fill, decide_eq_true hin, Bool.and_true]

/-! ### Device interface -/

variable {κ α : Type}

/-- Tell the computation one more word, truncated for convenience; no effect
for words within the (generous) limit. -/
def tell (S : Late κ α) (w : α → ℕ) : Late κ α :=
  S.more (fun x => min (w x) (2 ^ (S.n x ^ 2))) fun _ =>
    ((IsPoly.self.pow 2).add (IsPoly.const 1)).mono
      (Eventually.of_forall fun _ =>
        (Nat.size_le_size (min_le_right ..)).trans Nat.size_pow.le)

/-- A field with boundaries free of charge, within tape width `w`. -/
structure Slot.Valid (S : Late κ α) (w : α → ℕ) (f : α → Slot) : Prop where
  fits : ∀ᶠ x in S.l, (f x).stop ≤ w x
  start : Free S (fun x => (f x).start)
  len : Free S (fun x => (f x).len)

/-- Family of attainable tapes, closed under the basic reversible field operation. -/
structure Device (S : Late κ α) (w : α → ℕ) where
  reaches : (α → ℕ) → Prop
  width : ∀ᶠ x in S.l, w x ≤ S.n x ^ 2
  size {t} : reaches t → ∀ᶠ x in S.l, (t x).size ≤ w x
  shift {t} (ht : reaches t) {f} (hf : Slot.Valid S w f)
      {b : α → Bool} {v : α → ℤ} :
    Free (tell S (fun x => (f x).put (t x) 0)) b →
    Free (tell S (fun x => (f x).put (t x) 0)) v →
    reaches (fun x => (f x).shift (t x) (b x) (v x))

/-! ### Tape reading and operand access -/

variable {β : Type} {S : Late κ α} {T : Late κ β} {p : β → α}

lemma ext_tell (S : Late κ α) (z) :
    S.Ext (tell S z) (fun x => x) := Late.Ext.more _

lemma of_tell (e : S.Ext T p) {z : α → ℕ} (hz : Free T (fun x => z (p x))) :
    (tell S z).Ext T p := by
  unfold tell
  apply e.of_more
  nc

lemma tell_free {z : α → ℕ} (hz : ∀ᶠ x in S.l, (z x).size ≤ S.n x ^ 2) :
    Free (tell S z) z := by
  unfold tell
  apply Free.extra.congr
  exact hz.mono fun _ h => min_eq_left (Nat.size_le.mp h).le

namespace Slot

/-- Field position and length satisfy cost and polynomial bounds. -/
structure Priced (S : Late κ α) (f : α → Slot) : Prop where
  start : Free S (fun x => (f x).start)
  len : Free S (fun x => (f x).len)
  ps : S.Poly (fun x => (f x).start)
  pl : S.Poly (fun x => (f x).len)

variable {f : α → Slot} {w : α → ℕ}

lemma Valid.priced (hf : Slot.Valid S w f) (hw : ∀ᶠ x in S.l, w x ≤ S.n x ^ 2) :
    Priced S f :=
  let h := (Late.Poly.n.pow 2).mono hw
  ⟨hf.start, hf.len,
   h.mono (hf.fits.mono fun _ h => (Nat.le_add_right ..).trans h),
   h.mono (hf.fits.mono fun _ h => (Nat.le_add_left ..).trans h)⟩

namespace Priced

lemma lift (hf : Priced S f) (e : S.Ext T p) : Priced T (fun x => f (p x)) :=
  ⟨hf.start.lift e, hf.len.lift e, hf.ps.lift e, hf.pl.lift e⟩

lemma mem (hf : Priced S f) {i} (hi : Free S i) : Free S (fun x => i x ∈ (f x).range) := by
  simp only [Slot.mem_range]
  nc [hf.start, hf.len]

lemma put (hf : Priced S f) {t} (ht : Free S t) {v} (hv : Free S v) :
    Free S (fun x => (f x).put (t x) (v x)) := by
  obtain ⟨_, _, _, _⟩ := hf
  simp only [Slot.put, Slot.stop, BitVec.toNat_ofInt]
  nc

lemma read (hf : Priced S f) {t} (ht : Free S t) :
    Free S (fun x => (f x).read (t x)) := by
  obtain ⟨_, _, _, _⟩ := hf
  simp only [Slot.read, Slot.word, BitVec.toInt, BitVec.toNat_ofNat]
  nc

lemma shift (hf : Priced S f) {t} (ht : Free S t) {b} (hb : Free S b) {v} (hv : Free S v) :
    Free S (fun x => (f x).shift (t x) (b x) (v x)) := by
  unfold Slot.shift
  apply hf.put ht
  nc [hf.read ht]

end Priced

lemma Valid.free_read (hf : Slot.Valid S w f)
    (hw : ∀ᶠ x in S.l, w x ≤ S.n x ^ 2) {z t}
    (ht : Free (tell S z) t) :
    Free (tell S z) (fun x => (f x).read (t x)) :=
  ((hf.priced hw).lift (ext_tell S z)).read ht

end Slot

end OAI.MathematicalPhysics.NewtonianGravity.One.Processor

/-!
## Discrete processing theorem (§O): specification

Across a family of processor uses, with read-only operands (settings and a
measurement bus), program the virtual cell permutation to realize a match
from an inbound to an outbound codec. See `Codec`. No behavior specified
on other inputs. The `Device` abstraction allows separating the matching
proof from a compilation proof.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Processor

open Three Filter
open NC (Late)

/-- Resources for the discrete match. Knobs are per outer/design parameter.
Scenarios may include varying program settings; ultimately we specify the
program as a function of the outer parameter.
-/
structure Task {κ α : Type} (D : Dim) (S : Late κ α) where
  knobs : κ → Knobs
  virtual : κ → Virtual D
  settings : α → Setting D
  bus : α → ℕ
  /-- Slack scale -/
  a : α → ℝ
  rate : S.rate = (fun i => (knobs i).prog)
  grid : Tendsto (fun i => (knobs i).grid) S.outer atTop
  universal : ∀ᶠ i in S.outer, VirtualFor (knobs i) (virtual i)
  operand : S.inp =ᶠ[S.l] fun x => NC.code (settings x, bus x)
  subscale : Subscale S.l a S.L
  headroom : Moderate S.l a (Codec.headroom S)

variable {κ α : Type} {D : Dim} {S : Late κ α}

namespace Task

variable (T : Task D S)

def board (x : α) : Grid D.d :=
  (T.knobs (S.proj x)).board 0 (S.n x)

abbrev Cells := (x : α) → (T.board x).Idx

/-- The permutation selected by the setting and bus. -/
def perm (x : α) : Equiv.Perm (T.board x).Idx :=
  (T.board x).perm (T.virtual (S.proj x) (S.n x) (T.settings x)) (T.bus x)

/-- Transformation realizable with some program per outer parameter.
This specialization guarantee is only for scenarios bearing the selected
program as a read-only operand. Applications allow a sufficiently rich
family of scenarios to take advantage of it. -/
def Realizes (i j : T.Cells) : Prop :=
  ∃ program : κ → ℕ, ∀ᶠ x in S.l,
    (T.settings x).head.prog = program (S.proj x) → T.perm x (i x) = j x

/-- Cell centers agree to super-power accuracy with decoded points. -/
def At (i : T.Cells) (e : α → Codec D) (k : α → ℤ) (Y : α → D.Z) : Prop :=
  Tiny S.l S.L (fun x => (T.board x).center (i x) - (e x).decode (k x) (Y x))

end Task

/-- Discrete processing theorem. Cell matching, to tiny errors in standardized
coordinates. The accuracy guarantees hold eventually; see also the conditional
realization guarantee in `Task.Realizes`.
-/
def DiscreteTheorem : Prop :=
  ∀ {κ α : Type} {D : Dim} {S : Late κ α} (T : Task D S)
    {e f : α → Codec D} {i : T.Cells} {k Y},
    Codec.Good S T.a e → Codec.Good S T.a f →
    Codec.Stretch S T.a e f →
    Codec.Bounded S e k Y (3/2) →
    T.At i e k Y →
    ∃ k' Y' j,
      Codec.Bounded S f k' Y' 2 ∧
      Tiny S.l T.a (fun x => (f x).standard (k' x) - (e x).standard (k x)) ∧
      Tiny S.l T.a (Y' - Y) ∧
      T.At j f k' Y' ∧
      T.Realizes i j

/-! ### Intermediate compilation theorem

Clear the high sign bits in the last coordinate and use them as a scratch region.
The rest is our tape during the match.
-/

namespace Task

variable (T : Task D S)

def scratch (x : α) : ℕ := ⌈(T.knobs (S.proj x)).prog * S.n x⌉₊

def width (x : α) : ℕ := (T.board x).bits - T.scratch x

/-- Field per axis during the match. -/
def slot (x : α) (u : Axis D.d) : Slot where
  start := (T.board x).start u
  len := if u = Codec.last D then (T.board x).depth - T.scratch x else (T.board x).depth

def Narrow (i : T.Cells) : Prop :=
  ∀ᶠ x in S.l, ∀ u, Fits (T.slot x u).len (i x u).toInt

def Reads (t : α → ℕ) (i : T.Cells) : Prop :=
  ∀ᶠ x in S.l, ∀ u, (T.slot x u).read (t x) = (i x u).toInt

end Task

/-- Attainable tapes from narrow inputs can be compiled as virtual programs. -/
def CompileTheorem : Prop :=
  ∀ {κ α : Type} {D : Dim} {S : Late κ α} (T : Task D S) (i : T.Cells), T.Narrow i →
    ∃ d : Device S T.width,
      (∃ t, d.reaches t ∧ T.Reads t i) ∧
      ∀ t, d.reaches t → ∃ j, T.Reads t j ∧ T.Realizes i j

/-!
## Task geometry and cell matching
-/

namespace Task

variable (T : Task D S)

/-! ### Grid dimensions -/

lemma bits_eq (x) : (T.board x).bits = (D.d + D.d) * (T.board x).depth :=
  Grid.bits_uniform ..

lemma depth_eq (x) :
    (T.board x).depth = ⌈(T.knobs (S.proj x)).grid * S.n x⌉₊ := rfl

lemma depth_lower (k : ℕ) : ∀ᶠ x in S.l, k * S.n x ≤ (T.board x).depth := by
  have h := (T.grid.comp S.tendsto_proj).eventually (eventually_ge_atTop (k : ℝ))
  refine h.mono fun x hx => ?_
  rw [depth_eq, ← Nat.cast_le (α := ℝ), Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)).trans (Nat.le_ceil _)

lemma scratch_le (x) : T.scratch x ≤ S.n x :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by simpa only [T.rate] using S.rate_le_one (S.proj x)))

lemma depth_le_bits (x) : (T.board x).depth ≤ (T.board x).bits := by
  rw [bits_eq]
  exact Nat.le_mul_of_pos_left _ (by have := D.two_le; omega)

lemma width_le_bits (x) : T.width x ≤ (T.board x).bits := Nat.sub_le ..

lemma scratch_le_depth (x) : T.scratch x ≤ (T.board x).depth :=
  (T.scratch_le x).trans ((T.knobs (S.proj x)).le_gridDepth _)

lemma width_add_scratch (x) :
    T.width x + T.scratch x = (T.board x).bits :=
  Nat.sub_add_cancel ((T.scratch_le_depth x).trans (T.depth_le_bits x))

lemma eventually_deep : ∀ᶠ x in S.l, T.scratch x + S.n x < (T.board x).depth := by
  filter_upwards [T.depth_lower 3, S.tendsto_n.eventually (eventually_gt_atTop 0)] with x hx hn
  have := T.scratch_le x
  omega

lemma width_pos {x} (h : T.scratch x < (T.board x).depth) : 0 < T.width x :=
  Nat.sub_pos_of_lt (h.trans_le (T.depth_le_bits x))

lemma bits_upper (i) : ∀ᶠ x in S.fiber i, (T.board x).bits ≤ S.n x ^ 2 := by
  let c := ⌈(T.knobs i).grid⌉₊
  have hc : _ ≤ (c : ℝ) := Nat.le_ceil (T.knobs i).grid
  filter_upwards [S.proj_ok i, (S.big i).eventually (eventually_ge_atTop ((D.d + D.d) * c))]
    with x he hn
  have hd : (T.board x).depth ≤ c * S.n x := by
    rw [depth_eq, he, Nat.ceil_le, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  rw [bits_eq, pow_two]
  exact (Nat.mul_le_mul_left _ hd).trans
    ((Nat.mul_assoc ..).symm.le.trans (Nat.mul_le_mul_right _ hn))

lemma width_upper : ∀ᶠ x in S.l, T.width x ≤ S.n x ^ 2 :=
  S.eventually_l.mpr (Eventually.of_forall fun i =>
    (T.bits_upper i).mono fun x h => (T.width_le_bits x).trans h)

/-! ### Field addresses -/

lemma start_eq (x u) :
    (T.slot x u).start = (finSumFinEquiv u).val * (T.board x).depth :=
  Grid.start_uniform ..

lemma slot_len_le (x u) : (T.slot x u).len ≤ (T.board x).depth := by
  dsimp [slot]; split
  · exact Nat.sub_le ..
  · exact le_rfl

lemma slot_last_len (x) :
    (T.slot x (Codec.last D)).len = (T.board x).depth - T.scratch x := by
  dsimp [slot]; rw [ite_eq_left rfl]

private lemma last_number :
    (finSumFinEquiv (Codec.last D)).val.succ = D.d + D.d := by
  change D.d + (D.d - 1) + 1 = _
  have := D.two_le
  omega

lemma slot_last_stop (x) : (T.slot x (Codec.last D)).stop = T.width x := by
  rw [Slot.stop, slot_last_len, ← Nat.add_sub_assoc (T.scratch_le_depth x),
    start_eq, ← Nat.succ_mul, last_number, width, bits_eq]

lemma stop_le_start (x) {u v : Axis D.d} (h : finSumFinEquiv u < finSumFinEquiv v) :
    (T.slot x u).stop ≤ (T.slot x v).start := by
  rw [Slot.stop, start_eq, start_eq]
  refine (Nat.add_le_add_left (T.slot_len_le x u) _).trans ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

lemma stop_le_last (x) {u} (h : u ≠ Codec.last D) :
    (T.slot x u).stop ≤ (T.slot x (Codec.last D)).start := by
  apply T.stop_le_start
  apply lt_of_le_of_ne _ (finSumFinEquiv.injective.ne h)
  have := last_number (D := D)
  omega

lemma stop_le_width (x u) : (T.slot x u).stop ≤ T.width x := by
  rw [← T.slot_last_stop x]
  by_cases h : u = Codec.last D
  · rw [h]
  · exact (T.stop_le_last x h).trans (Nat.le_add_right ..)

lemma slots_disjoint (x) {u v} (hne : u ≠ v) :
    Disjoint (T.slot x u).range (T.slot x v).range := by
  rcases lt_or_gt_of_ne (finSumFinEquiv.injective.ne hne) with h | h
  · exact Set.disjoint_left.mpr fun _ hu hv => hu.2.not_ge ((T.stop_le_start x h).trans hv.1)
  · exact Set.disjoint_left.mpr fun _ hu hv => hv.2.not_ge ((T.stop_le_start x h).trans hu.1)

/-! ### Cost of grid dimensions -/

open NC

section

variable {X : Ctx α} {i : κ}

lemma runs_depth (hn : Runs .nc X S.n) (hi : ∀ᶠ x in X.l, S.proj x = i) :
    Runs .nc X (fun x => (T.board x).depth) := by
  have : Runs .nc X (fun x => ⌈(T.knobs i).grid * S.n x⌉₊) := by nc
  exact this.congr (hi.mono fun x h => by rw [T.depth_eq, h])

lemma runs_scratch (hn : Runs .nc X S.n) (hi : ∀ᶠ x in X.l, S.proj x = i) :
    Runs .nc X T.scratch := by
  have : Runs .nc X (fun x => ⌈(T.knobs i).prog * S.n x⌉₊) := by nc
  exact this.congr (hi.mono fun x h => by rw [scratch, h])

lemma runs_bits (hn : Runs .nc X S.n) (hi : ∀ᶠ x in X.l, S.proj x = i) :
    Runs .nc X (fun x => (T.board x).bits) := by
  simp only [T.bits_eq]
  nc [T.runs_depth hn hi]

lemma runs_width (hn : Runs .nc X S.n) (hi : ∀ᶠ x in X.l, S.proj x = i) :
    Runs .nc X T.width := (T.runs_bits hn hi).sub (T.runs_scratch hn hi)

end

lemma free_depth : Free S (fun x => (T.board x).depth) :=
  fun _ _ => Eventually.of_forall fun i => (T.runs_depth Runs.n (S.proj_ok i)).up

lemma free_scratch : Free S T.scratch :=
  fun _ _ => Eventually.of_forall fun i => (T.runs_scratch Runs.n (S.proj_ok i)).up

/-!
### Fine cells

§O. Mesh smaller than any inverse power, and application of the discrete
match to points in cells.
-/

lemma tiny_mesh : Tiny S.l S.L (fun x => (T.board x).mesh) := by
  refine tiny_iff.mpr fun k => ?_
  filter_upwards [T.depth_lower k, S.tendsto_L.eventually (eventually_ge_atTop 2)] with x hx hL
  rw [Real.norm_of_nonneg (Grid.mesh_pos _).le, Grid.mesh, one_div]
  refine inv_anti₀ (scaleBar_pow_pos ..) ?_
  rw [scaleBar, abs_of_pos (S.L_pos _), max_eq_left hL, Late.L, ← pow_mul, Nat.mul_comm]
  exact pow_le_pow_right₀ one_le_two hx

lemma tiny_offset {z : α → D.Z} (hz : ∀ᶠ x in S.l, z x ∈ (T.board x).box) :
    Tiny S.l S.L (fun x => (T.board x).offset (z x)) := by
  refine T.tiny_mesh.of_le ?_
  filter_upwards [hz, T.eventually_deep] with x hz hx
  have h : (T.board x).Valid := fun _ => Nat.zero_lt_of_lt hx
  exact ((T.board x).norm_le_of_mem_offsets
      ((T.board x).offset_mem h hz)).trans (half_le_self (Grid.mesh_pos _).le)

/-- Apply the discrete match theorem. In scenarios, take an input point
given by the inbound codec exactly, and *any* output in the destination cell.
Then there is a matched outbound decoded point (allowing a super-small error).
Get equality to the given output upon specializing the program. -/
lemma land (discrete : DiscreteTheorem)
    {z z' : α → D.Z}
    (hz : ∀ᶠ x in S.l, z x ∈ (T.board x).box)
    (hz' : ∀ᶠ x in S.l, z' x ∈ (T.board x).box)
    (hdest : ∀ᶠ x in S.l,
      (T.board x).index (z' x) = T.perm x ((T.board x).index (z x)))
    {e f : α → Codec D} {k Y}
    (hin : Codec.Good S T.a e) (hout : Codec.Good S T.a f)
    (stretch : Codec.Stretch S T.a e f)
    (bd : Codec.Bounded S e k Y (3/2))
    (h : ∀ᶠ x in S.l, z x = (e x).decode (k x) (Y x)) :
    ∃ k' Y', ∃ (y : α → D.Z),
      Codec.Bounded S f k' Y' 2 ∧
      Tiny S.l T.a (fun x => (f x).standard (k' x) - (e x).standard (k x)) ∧
      Tiny S.l T.a (Y' - Y) ∧
      Tiny S.l S.L (fun x => y x - (f x).decode (k' x) (Y' x)) ∧
      ∃ program : κ → ℕ, ∀ᶠ x in S.l,
        (T.settings x).head.prog = program (S.proj x) → y x = z' x := by
  have ha : T.At (fun x => (T.board x).index (z x)) e k Y :=
    (T.tiny_offset hz).neg.congr (h.mono fun x hx => by dsimp only; rw [Grid.offset, neg_sub, hx])
  obtain ⟨k', Y', j, bd', ek, eY, ha', p, hp⟩ := discrete T hin hout stretch bd ha
  refine ⟨k', Y', fun x => (T.board x).center (j x) + (T.board x).offset (z' x),
    bd', ek, eY, ?_, p, ?_⟩
  · exact ((T.tiny_offset hz').add ha').congr (Eventually.of_forall fun _ => by
      dsimp only; rw [← add_sub_assoc, add_comm])
  · filter_upwards [hdest, hp] with x hd hp he
    rw [← hp he, ← hd, Grid.center_index_add_offset]

end Task
end OAI.MathematicalPhysics.NewtonianGravity.One.Processor
