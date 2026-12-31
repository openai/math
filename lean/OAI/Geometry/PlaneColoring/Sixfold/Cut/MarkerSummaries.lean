module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.PackedSlots
public import OAI.Geometry.PlaneColoring.Sixfold.WheelCandidate

/-!
# Summaries

A mark packs letter occurrence and residue information. We index it by
palettes, using the positions with four elements for residue pairs
(index = complement).

A supply packs six sets of palettes. In slot `i` it records the letter
of that slot and, for each *missing* color, the singleton. Thus a union of
supplies over a set of (actual) words records which letters may occur and
which colors are unanimous in each slot.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

open Words

def cardBits (k : Nat) : Mark :=
  staticVec (tabulate 64 (fun i => (maskCount (BitVec.ofNat 6 i)).toNat == k))

lemma bit_cardBits (k p) : bit (cardBits k) p ↔ p.card = k := by
  rw [bit, cardBits, staticVec_eq, get_tabulate _ (mask_lt p), BitVec.ofNat_toNat,
    beq_iff_eq, ← paletteOf_card]
  simp

def letterBits (x : Raw) : Mark :=
  slotsOr (fun i => singletonBit (slot x i))

def oppositeBits (x : Raw) : Mark :=
  let f (i : Hex) := singletonBit (slot x i ||| slot x (i+3))
  f 0 ||| f 1 ||| f 2

def mark (x : Raw) : Mark :=
  letterBits x ||| (oppositeBits x &&& cardBits 4)

lemma bit_letterBits (w p) : bit (letterBits (raw w)) p ↔ ∃ i, p = w i := by
  simp [letterBits, bit_slotsOr, bit_singleton]

private lemma exists_first_three (P : Hex → Prop) (h : ∀ i, P (i+3) ↔ P i) :
    (∃ i, P i) ↔ ((P 0 ∨ P 1) ∨ P 2) := by
  rw [hex_exists, show P 3 ↔ P 0 from h 0, show P 4 ↔ P 1 from h 1,
    show P 5 ↔ P 2 from h 2]
  tauto

lemma bit_oppositeBits (w p) :
    bit (oppositeBits (raw w)) p ↔ ∃ i, p = w i ∪ w (i+3) := by
  rw [exists_first_three]
  · simp [oppositeBits, bit_singleton, paletteOf_or]
  · intro i
    rw [add_assoc, show (3 : Hex) + 3 = 0 from rfl, add_zero, Finset.union_comm]

private lemma compl_two (p : Palette) : pᶜ.card = 2 ↔ p.card = 4 := by
  rw [Finset.card_compl, show Fintype.card Color = 6 from rfl]
  omega

lemma bit_mark (w p) :
    bit (mark (raw w)) p ↔ (∃ i, p = w i) ∨ pᶜ ∈ residue w := by
  rw [mark, bit_or, bit_and, bit_letterBits, bit_oppositeBits, bit_cardBits, and_comm]
  simp only [residue, Set.mem_ofPred_eq, compl_two, compl_inj_iff]

/-- Union of marks of actual words. -/
def worldMark (W : World) : Mark := by
  classical
  exact tabulate 64 (fun i => decide (∃ w ∈ W.actual, (mark (raw w)).getLsbD i = true))

lemma bit_worldMark_exists (W p) :
    bit (worldMark W) p ↔ ∃ w ∈ W.actual, bit (mark (raw w)) p := by
  classical
  rw [bit, worldMark, get_tabulate _ (mask_lt p), decide_eq_true_eq]
  rfl

lemma bit_worldMark (W p) :
    bit (worldMark W) p ↔ p ∈ W.letters ∨ pᶜ ∈ W.r := by
  simp only [bit_worldMark_exists, bit_mark, and_or_left, exists_or,
    World.letters, World.r, Set.mem_ofPred_eq]
  simp [eq_comm]

lemma bit_worldMark_letters (W : World) {p : Palette} (hp : p.card ≤ 3) :
    bit (worldMark W) p ↔ p ∈ W.letters := by
  rw [bit_worldMark, or_iff_left]
  rintro ⟨_,_,h,_⟩
  have := (compl_two p).mp h
  omega

lemma bit_worldMark_r (W : World) {p : Palette} (hp : p.card = 2) :
    bit (worldMark W) pᶜ ↔ p ∈ W.r := by
  rw [bit_worldMark, compl_compl, or_iff_right]
  intro h
  have := (W.letter_size h).2
  rw [Finset.card_compl, hp] at this
  revert this
  decide

lemma mark_sub_world {W : World} {w} (h : w ∈ W.actual) :
    sub (mark (raw w)) (worldMark W) :=
  sub_mark.mpr fun p hp => (bit_worldMark_exists W p).mpr ⟨w,h,hp⟩

def asColor (i : Hex) : Color := i

def absentBit (x : BitVec 6) (a : Color) : Mark :=
  (~~~(x.extractLsb' (staticNat a.val) 1)).setWidth 64 <<< staticNat (({a} : Palette).mask.toNat)

private lemma bit_absentBit (x a p) :
    bit (absentBit x a) p ↔ p = {a} ∧ a ∉ paletteOf x := by
  have e : absentBit x a =
      if a ∈ paletteOf x then 0 else singletonBit (({a} : Palette).mask) := by
    rw [absentBit, staticNat_eq, staticNat_eq]
    have h : ~~~(x.extractLsb' a.val 1) =
        if a ∈ paletteOf x then 0#1 else 1#1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have : j = 0 := by omega
      rw [this, BitVec.getLsbD_not, BitVec.getLsbD_extractLsb']
      simp only [mem_paletteOf, Nat.zero_lt_succ, decide_true, Bool.true_and,
        Nat.add_zero]
      cases x.getLsbD a.val <;> rfl
    rw [h]
    split
    · simp
    · rfl
  rw [e]
  split <;> simp [*, bit_singleton]

def unitSupply (x : BitVec 6) : Mark :=
  singletonBit x ||| slotsOr (fun i => absentBit x (asColor i))

lemma bit_unitSupply (x p) :
    bit (unitSupply x) p ↔ p = paletteOf x ∨ ∃ a, p = {a} ∧ a ∉ paletteOf x := by
  simp only [unitSupply, bit_or, bit_singleton, bit_slotsOr, bit_absentBit]
  rfl

def supply (x : Raw) : Supply := slots (fun i => unitSupply (slot x i))

lemma bit_supply (w i p) :
    bit (slot (supply (raw w)) i) p ↔ p = w i ∨ ∃ a, p = {a} ∧ a ∉ w i := by
  simp [supply, bit_unitSupply]
