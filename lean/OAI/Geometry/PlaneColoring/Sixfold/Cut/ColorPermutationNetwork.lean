module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.PackedSlots

/-!
# Color permutation network

To relabel a word, a mark or a supply by a permutation of colors,
we use a straight-line bit-swap network. The permutation is specified
by switch bits in execution order for the transpositions given below
(a Waksman-style layout). It is *not* necessary to prove that all
permutations can be expressed this way, only to prove correctness of
every network.

Swapping colors `i`, `j` (`i < j`):

* in each slot of a word, one bit pair is exchanged at distance `j-i`;
* in a mark or supply slot, all bit pairs whose palette indices differ
  by swapping `i`, `j` are exchanged. Crucially all pairs have the same
  distance `2^j - 2^i`. Thus we can operate on the whole packed value
  with a few bitwise instructions per switch.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut

open Words

/-- Symmetry specifier; color switches in bits `4` through `14`. -/
abbrev Sy := BitVec 15

namespace Switch

structure Gate where
  i : Color
  j : Color
  idx : Nat
  lt : i < j := by decide

/-- Color permutation of a single switch. -/
def Gate.perm (g : Gate) (s : Sy) : Equiv.Perm Color :=
  if s.getLsbD g.idx then Equiv.swap g.i g.j else Equiv.refl _

variable {n : Nat}

/-- `lo` marks the lower half of the bit pairs; upper halves
are `d` positions higher. -/
def switch (on : Bool) (d : Nat) (lo x : BitVec n) : BitVec n :=
  let t := (x ^^^ (x >>> d)) &&& (if on then lo else 0)
  (x ^^^ t) ^^^ (t <<< d)

def one (i : Color) : BitVec 6 :=
  tabulate 6 (fun k => k == i.val)

def mask (i j : Color) : Mark :=
  tabulate 64 (fun k => k.testBit i.val && !k.testBit j.val)

def gap (i j : Color) : Nat := 2 ^ j.val - 2 ^ i.val

def repeatSlots (x : BitVec n) : Slots n := slots (fun _ => x)

def oneWord (s : Sy) (g : Gate) (x : Raw) : Raw :=
  switch (s.getLsbD (staticNat g.idx)) (staticNat (g.j.val - g.i.val))
    (staticVec (repeatSlots (one g.i))) x

def oneMark (s : Sy) (g : Gate) (x : Mark) : Mark :=
  switch (s.getLsbD (staticNat g.idx)) (staticNat (gap g.i g.j))
    (staticVec (mask g.i g.j)) x

def oneSupply (s : Sy) (g : Gate) (x : Supply) : Supply :=
  switch (s.getLsbD (staticNat g.idx)) (staticNat (gap g.i g.j))
    (staticVec (repeatSlots (mask g.i g.j))) x

def gates : List Gate :=
  [⟨0,1,4,by decide⟩, ⟨2,3,5,by decide⟩, ⟨4,5,6,by decide⟩,
   ⟨0,2,7,by decide⟩, ⟨2,4,8,by decide⟩, ⟨0,2,9,by decide⟩,
   ⟨1,3,10,by decide⟩, ⟨3,5,11,by decide⟩, ⟨1,3,12,by decide⟩,
   ⟨0,1,13,by decide⟩, ⟨2,3,14,by decide⟩]

def run {α : Type} (f : Gate → α → α) (l : List Gate) : α → α :=
  List.rec (motive := fun _ => α → α) id (fun g _ r x => r (f g x)) l

def colorPerm (s : Sy) : List Gate → Equiv.Perm Color
  | [] => Equiv.refl _
  | g::l => (g.perm s).trans (colorPerm s l)

def recolorWord (s : Sy) (x : Raw) : Raw :=
  run (oneWord s) gates x

def recolorMark (s : Sy) (x : Mark) : Mark :=
  run (oneMark s) gates x

def recolorSupply (s : Sy) (x : Supply) : Supply :=
  run (oneSupply s) gates x

/-! ### Bit-level correctness criterion -/

lemma run_nil {α} (f : Gate → α → α) (x) : run f [] x = x := rfl
lemma run_cons {α} (f : Gate → α → α) (g l x) :
    run f (g::l) x = run f l (f g x) := rfl

/-- When enabled, a switch sends source bit `src` to destination bit
`dst`, provided that exactly the following local mask pattern holds.
We also require a global shift identity between high and low masks. -/
def Fits (d : Nat) (lo hi : BitVec n) (src dst : Nat) : Prop :=
  dst < n ∧
  ((lo.getLsbD dst = true ∧ hi.getLsbD dst = false ∧ src = d + dst)
  ∨ (lo.getLsbD dst = false ∧ hi.getLsbD dst = true ∧ dst = d + src)
  ∨ (lo.getLsbD dst = false ∧ hi.getLsbD dst = false ∧ src = dst))

lemma Fits.repeatSlots {d a b} {lo hi : BitVec n} (h : Fits d lo hi a b) (k : Hex) :
    Fits d (repeatSlots lo) (repeatSlots hi) (n*k.val + a) (n*k.val + b) := by
  refine ⟨slot_bit_lt k h.1, ?_⟩
  simp only [← get_slot _ k h.1, Switch.repeatSlots, slot_slots]
  exact h.2.imp
    (fun ⟨l,t,e⟩ => ⟨l,t, by omega⟩)
    (Or.imp (fun ⟨l,t,e⟩ => ⟨l,t, by omega⟩) (fun ⟨l,t,e⟩ => ⟨l,t, by omega⟩))

lemma switch_false (d) (lo x : BitVec n) : switch false d lo x = x := by
  simp [switch]

lemma Fits.correct {d a b} {lo hi : BitVec n} (h : Fits d lo hi a b)
    (shift : lo <<< d = hi) (x : BitVec n) :
    (switch true d lo x).getLsbD b = x.getLsbD a := by
  simp only [switch, ite_true, BitVec.shiftLeft_and_distrib, shift, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, decide_eq_true h.1]
  rcases h.2 with ⟨l,t,rfl⟩ | ⟨l,t,rfl⟩ | ⟨l,t,rfl⟩
  · simp [l,t]
  · simp [l,t, show ¬ d+a < d by omega]
    cases x.getLsbD a <;> cases x.getLsbD (d+a) <;> rfl
  · simp [l,t]

lemma shift_word (i j : Color) (h : i < j) :
    repeatSlots (one i) <<< (j.val - i.val) = repeatSlots (one j) := by
  revert i j; decide +kernel

lemma shift_mark (i j : Color) (h : i < j) :
    mask i j <<< gap i j = mask j i ∧
    repeatSlots (mask i j) <<< gap i j = repeatSlots (mask j i) := by
  revert i j; decide +kernel

lemma fits_word (i j : Color) (h : i < j) (c : Color) :
    Fits (j.val - i.val) (one i) (one j) c.val (Equiv.swap i j c).val := by
  unfold Fits
  revert i j c; decide +kernel

private def swapSix (i j : Color) (x : BitVec 6) :=
  switch true (j.val - i.val) (one i) x

private lemma palette_swapSix {i j : Color} (h : i < j) (x : BitVec 6) :
    paletteOf (swapSix i j x) = (paletteOf x).image (Equiv.swap i j) := by
  have shift : one i <<< (j.val - i.val) = one j := by
    revert i j; decide +kernel
  ext c
  obtain ⟨c,rfl⟩ := (Equiv.swap i j).surjective c
  simp only [mem_paletteOf, swapSix, (fits_word i j h c).correct shift x]
  simp [mem_paletteOf]

lemma fits_mark (i j : Color) (h : i < j) (p : Palette) :
    Fits (gap i j) (mask i j) (mask j i)
      p.mask.toNat (Palette.mask (p.image (Equiv.swap i j))).toNat := by
  have e : Palette.mask (p.image (Equiv.swap i j)) = swapSix i j p.mask := by
    apply paletteOf_injective
    rw [paletteOf_mask, palette_swapSix h, paletteOf_mask]
  rw [e]
  clear e
  generalize p.mask = x
  unfold Fits
  have b : (swapSix i j x).toNat < 64 := BitVec.isLt _
  simp only [mask, get_tabulate _ b]
  clear b
  revert i j x
  decide +kernel

/-! ### Putting the switches together -/

lemma get_oneWord (s : Sy) (g : Gate) (x : Raw) (k : Hex) (c : Color) :
    (slot (oneWord s g x) k).getLsbD (g.perm s c).val = (slot x k).getLsbD c.val := by
  rw [get_slot _ _ (g.perm s c).isLt, get_slot _ _ c.isLt]
  simp only [oneWord, staticVec_eq, staticNat_eq, Gate.perm]
  cases s.getLsbD g.idx
  · simp [switch_false]
  · simp only [ite_true]
    exact ((fits_word g.i g.j g.lt c).repeatSlots k).correct (shift_word _ _ g.lt) x

lemma bit_oneMark (s : Sy) (g : Gate) (x : Mark) (p : Palette) :
    bit (oneMark s g x) (p.image (g.perm s)) ↔ bit x p := by
  simp only [bit, oneMark, staticVec_eq, staticNat_eq, Gate.perm]
  cases s.getLsbD g.idx
  · simp [switch_false]
  · simp only [ite_true]
    rw [(fits_mark g.i g.j g.lt p).correct (shift_mark _ _ g.lt).1 x]

lemma bit_oneSupply (s : Sy) (g : Gate) (x : Supply) (k) (p : Palette) :
    bit (slot (oneSupply s g x) k) (p.image (g.perm s)) ↔ bit (slot x k) p := by
  rw [bit, bit, get_slot _ _ (mask_lt _), get_slot _ _ (mask_lt _)]
  simp only [oneSupply, staticVec_eq, staticNat_eq, Gate.perm]
  cases s.getLsbD g.idx
  · simp [switch_false]
  · simp only [ite_true]
    rw [((fits_mark g.i g.j g.lt p).repeatSlots k).correct (shift_mark _ _ g.lt).2 x]

end Switch

open Switch

def Sy.perm (s : Sy) : Equiv.Perm Color := colorPerm s gates

namespace Switch

lemma get_recolorWord (s : Sy) (x : Raw) (k) (c : Color) :
    (slot (recolorWord s x) k).getLsbD (s.perm c).val = (slot x k).getLsbD c.val := by
  unfold recolorWord Sy.perm
  generalize gates = l
  induction l generalizing c x with
  | nil => rw [run_nil, colorPerm]; rfl
  | cons g l ih => rw [run_cons, colorPerm, Equiv.trans_apply, ih, get_oneWord]

private lemma trans_image (p : Palette) (a b : Equiv.Perm Color) :
    p.image (a.trans b) = (p.image a).image b := by
  rw [Finset.image_image]
  rfl

lemma bit_recolorMark (s : Sy) (x : Mark) (p : Palette) :
    bit (recolorMark s x) (p.image s.perm) ↔ bit x p := by
  unfold recolorMark Sy.perm
  generalize gates = l
  induction l generalizing p x with
  | nil => simp [run_nil, colorPerm]
  | cons g l ih => rw [run_cons, colorPerm, trans_image, ih, bit_oneMark]

lemma bit_recolorSupply (s : Sy) (x : Supply) (k) (p : Palette) :
    bit (slot (recolorSupply s x) k) (p.image s.perm) ↔ bit (slot x k) p := by
  unfold recolorSupply Sy.perm
  generalize gates = l
  induction l generalizing p x with
  | nil => simp [run_nil, colorPerm]
  | cons g l ih => rw [run_cons, colorPerm, trans_image, ih, bit_oneSupply]
