module

public import OAI.Geometry.PlaneColoring.Words.Definitions
public import OAI.Geometry.PlaneColoring.PaletteMask

/-!
# Six slots of packed data

We use six-by-six bits for a word and six-by-64 for arrays of sets of
palettes. Little-endian, with palette-as-index via `Palette.mask`. These
representations have no restrictions: every packed word decodes to a
`Word`. Its letters need not be valid, of course.

Most of our certificate operations on slots are phrased without variable
indexing. `slots f` and `slotsOr f` allow using the semantic `Hex` index
directly. Wrap a natural argument in `staticNat` when it depends solely on
such an index and should be compiled to a literal by scalar reification.
Use `field` instead of `slot` for dynamic indexing.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

open Words

/-- Identity; the scalar reifier compiles closed powers as constants. -/
def staticNat (i : Nat) : Nat := i ^ 1
@[simp] lemma staticNat_eq (i) : staticNat i = i := pow_one _

def staticVec {n} (x : BitVec n) : BitVec n := BitVec.ofNat n (staticNat x.toNat)
@[simp] lemma staticVec_eq {n} (x : BitVec n) : staticVec x = x := by simp [staticVec]

variable {n : Nat}

abbrev Slots (n : Nat) := BitVec ((n + (n+n)) + (n + (n+n)))

def slots (f : Hex → BitVec n) : Slots n :=
  (f 5 ++ (f 4 ++ f 3)) ++ (f 2 ++ (f 1 ++ f 0))

def field (x : Slots n) (i : Nat) : BitVec n :=
  x.extractLsb' (n*i) n

def slot (x : Slots n) (i : Hex) : BitVec n :=
  x.extractLsb' (staticNat (n*i.val)) n

lemma field_val (x : Slots n) (i : Hex) : field x i.val = slot x i := by simp [field, slot]

lemma get_slot (x : Slots n) (i : Hex) {j} (hj : j < n) :
    (slot x i).getLsbD j = x.getLsbD (n*i.val + j) := by
  simp [slot, hj]

lemma slot_bit_lt (i : Hex) {j} (hj : j < n) :
    n*i.val + j < (n + (n+n)) + (n + (n+n)) := by
  have hi := Nat.mul_le_mul_left n (show i.val+1 ≤ 6 from ZMod.val_lt _)
  rw [Nat.mul_add] at hi
  omega

lemma hex_split (i : Hex) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i
  decide +kernel

@[simp] lemma slot_slots (f : Hex → BitVec n) (i) : slot (slots f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [get_slot _ _ hj]
  rcases hex_split i with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp (disch := omega) only [slots, ZMod.val_zero, show (1 : Hex).val = 1 from rfl,
      show (2 : Hex).val = 2 from rfl, show (3 : Hex).val = 3 from rfl,
      show (4 : Hex).val = 4 from rfl, show (5 : Hex).val = 5 from rfl,
      BitVec.getLsbD_append, ite_eq_left, ite_eq_right]
    congr 1; omega

lemma slots_ext {x y : Slots n} (h : ∀ i, slot x i = slot y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hn : n > 0 := by omega
  have hi : k / n < 6 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  let i : Hex := (⟨k/n,hi⟩ : Fin 6)
  have e : k = n*i.val + k%n := (Nat.div_add_mod k n).symm
  rw [e, ← get_slot _ i (Nat.mod_lt k hn), ← get_slot _ i (Nat.mod_lt k hn), h]

@[simp] lemma slot_zero (i) : slot (0 : Slots n) i = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [get_slot _ _ hj]; simp

@[simp] lemma slot_zero_vec (i) : slot (BitVec.ofNat _ 0 : Slots n) i = 0 := slot_zero i

@[simp] lemma slot_and (x y : Slots n) (i) : slot (x &&& y) i = slot x i &&& slot y i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [get_slot _ _ hj]

@[simp] lemma slot_or (x y : Slots n) (i) : slot (x ||| y) i = slot x i ||| slot y i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [get_slot _ _ hj]

def slotsOr (f : Hex → BitVec n) : BitVec n :=
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5

abbrev Raw := Slots 6
abbrev Mark := BitVec 64
abbrev Supply := Slots 64

def raw : Word ≃ Raw where
  toFun w := slots (fun i => (w i).mask)
  invFun x i := paletteOf (slot x i)
  left_inv w := by funext; simp
  right_inv x := by apply slots_ext; simp

@[simp] lemma slot_raw (w i) : slot (raw w) i = (w i).mask := by simp [raw]

/-! ### Subsets and palette-indexed bits -/

def sub (x y : BitVec n) : Prop := x &&& y = x
def disj (x y : BitVec n) : Prop := x &&& y = 0

lemma sub_iff {x y : BitVec n} :
    sub x y ↔ ∀ i, x.getLsbD i = true → y.getLsbD i = true := by
  constructor
  · intro h i
    rw [← h]; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases hi : x.getLsbD i <;> simp [hi, h]

lemma disj_iff {x y : BitVec n} :
    disj x y ↔ ∀ i, x.getLsbD i = true → y.getLsbD i = true → False := by
  constructor
  · intro h i hx hy
    have := congrArg (BitVec.getLsbD · i) h
    simp [hx, hy] at this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp
    exact fun hx => Bool.eq_false_iff.mpr (h i hx)

lemma sub.refl (x : BitVec n) : sub x x := sub_iff.mpr fun _ => id
lemma sub.trans {x y z : BitVec n} (h : sub x y) (h' : sub y z) : sub x z :=
  sub_iff.mpr fun i hx => sub_iff.mp h' i (sub_iff.mp h i hx)

lemma disj.symm {x y : BitVec n} (h : disj x y) : disj y x :=
  disj_iff.mpr fun i hy hx => disj_iff.mp h i hx hy

lemma disj.mono_left {x y z : BitVec n} (h : disj y z) (h' : sub x y) : disj x z :=
  disj_iff.mpr fun i hx => disj_iff.mp h i (sub_iff.mp h' i hx)

lemma sub_or_left (x y : BitVec n) : sub x (x ||| y) :=
  sub_iff.mpr fun i h => by simp [h]
lemma sub_or_right (x y : BitVec n) : sub y (x ||| y) :=
  sub_iff.mpr fun i h => by simp [h]
lemma or_sub {x y z : BitVec n} (hx : sub x z) (hy : sub y z) : sub (x ||| y) z :=
  sub_iff.mpr fun i h => by
    simp at h
    exact h.elim (sub_iff.mp hx i) (sub_iff.mp hy i)

lemma disj.sub_not {x y : BitVec n} (h : disj x y) : sub x (~~~y) :=
  sub_iff.mpr fun i hx => by
    have hy := Bool.eq_false_iff.mpr (disj_iff.mp h i hx)
    rw [BitVec.getLsbD_not, hy, decide_eq_true (BitVec.lt_of_getLsbD hx)]
    rfl

lemma sub_slots {x y : Slots n} : sub x y ↔ ∀ i, sub (slot x i) (slot y i) := by
  unfold sub
  simp_rw [← slot_and]
  exact ⟨fun h i => by rw [h], slots_ext⟩

lemma disj_slots {x y : Slots n} : disj x y ↔ ∀ i, disj (slot x i) (slot y i) := by
  unfold disj
  simp_rw [← slot_and]
  exact ⟨fun h i => by rw [h, slot_zero], fun h => slots_ext fun i => by rw [h,slot_zero]⟩

def bit (x : Mark) (p : Palette) : Prop := x.getLsbD p.mask.toNat = true

@[simp] lemma bit_zero (p) : ¬ bit 0 p := by simp [bit]
@[simp] lemma bit_zero_vec (p) : ¬ bit (0#64) p := bit_zero p
@[simp] lemma bit_or (x y p) : bit (x ||| y) p ↔ bit x p ∨ bit y p := by simp [bit]
@[simp] lemma bit_and (x y p) : bit (x &&& y) p ↔ bit x p ∧ bit y p := by simp [bit]

lemma mask_lt (p : Palette) : p.mask.toNat < 64 := p.mask.isLt

@[simp] lemma bit_not (x p) : bit (~~~x) p ↔ ¬ bit x p := by simp [bit, mask_lt]

lemma mark_ext {x y : Mark} (h : ∀ p, bit x p ↔ bit y p) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  specialize h (paletteOf (BitVec.ofNat 6 i))
  rw [bit, bit, mask_paletteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at h
  exact Bool.eq_iff_iff.mpr h

lemma sub_mark {x y : Mark} : sub x y ↔ ∀ p, bit x p → bit y p :=
  ⟨fun h p => sub_iff.mp h _, fun h => mark_ext fun p => by simpa using h p⟩

lemma disj_mark {x y : Mark} : disj x y ↔ ∀ p, bit x p → bit y p → False :=
  ⟨fun h p => disj_iff.mp h _, fun h => mark_ext fun p => by simpa using h p⟩

lemma hex_exists (P : Hex → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 := by
  suffices ∀ i, P i ↔
      ((i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) ∧ P i) from by
    rw [exists_congr this]
    simp [or_and_right, exists_or]
  intro i; rw [and_iff_right (hex_split i)]

lemma bit_slotsOr (f p) : bit (slotsOr f) p ↔ ∃ i, bit (f i) p := by
  simp [slotsOr, hex_exists, or_assoc]

/-- Build a mask according to a criterion on bit indices. -/
def tabulate (n : Nat) (f : Nat → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin n => f i.val))).cast (by simp)

lemma get_tabulate (f : Nat → Bool) {i} (hi : i < n) :
    (tabulate n f).getLsbD i = f i := by
  rw [tabulate, BitVec.getLsbD_cast]
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [hi]

def singletonBit (x : BitVec 6) : Mark := 1#64 <<< x.toNat

lemma bit_singleton (x p) : bit (singletonBit x) p ↔ p = paletteOf x := by
  rw [← Palette.mask_injective.eq_iff, mask_paletteOf, ← BitVec.toNat_inj]
  simp only [bit, singletonBit, BitVec.getLsbD_shiftLeft, decide_eq_true (mask_lt p),
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, BitVec.getLsbD_one]
  simp; omega
