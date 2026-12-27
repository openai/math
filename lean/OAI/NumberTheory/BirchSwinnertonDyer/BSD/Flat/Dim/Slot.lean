module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Cut
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Single worker task slot: format

One plate task at most. The slot descriptor fixes task parameters and
port specifications; metadata packets for variable lengths; payload packets
hold the concatenation of row words. Slot capacity m for payload packets.

At each port the lane lengths may vary, but their sum is fixed by the descriptor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

namespace Params

variable (p : Params)

/-- Bit width for slot metadata fields (poly(n)). -/
def sbits := p.n ^ 3

abbrev Lane := Fin p.q
abbrev Packet := p.Lane → Bool

def lane : p.Low ≃ p.Lane := Fintype.equivFinOfCardEq (Binary.card _)

end Params

namespace Reflex

open Plate
open scoped Classical

variable (p : Params)

/-- Pages for a row of width b; zero for width zero. -/
def pages (b : ℕ) := b ⌈/⌉ p.q

lemma q_pos : 0 < p.q := Nat.pow_pos (by decide)



lemma pages_floor (b) : b ≤ pages p b * p.q := by
  rw [mul_comm, ← ceilDiv_le_iff_le_mul (q_pos p)]
  exact le_rfl

lemma div_lt_pages {i b} (h : i < b) : i / p.q < pages p b :=
  (Nat.div_lt_iff_lt_mul (q_pos p)).mpr (lt_of_lt_of_le h (pages_floor _ _))

lemma pages_zero : pages p 0 = 0 := by simp [pages]

lemma pages_Q : pages p p.Q = p.w := smul_ceilDiv (q_pos p) _

abbrev MetaBit := Fin p.sbits

/-- A row is encoded privately, with length pages and payload pages. -/
abbrev Strip := p.Low → Word

namespace Strip

variable {p}

def len (x : Strip p) (l : p.Lane) := (x (p.lane.symm l)).1

def payload (x : Strip p) (k : ℕ) : Bool :=
  match locate (len x) k with
  | none => false
  | some l => (x (p.lane.symm l)).2.getLsbD (k - start (len x) l)


def block (x : Strip p) (j : ℕ) : p.Packet := fun l ↦ payload x (j*p.q+l)

def widths (x : Strip p) (i : MetaBit p) : p.Packet :=
  fun l ↦ (len x l).testBit i

lemma total (x : Strip p) : ∑ l, len x l = ∑ l, (x l).1 :=
  Equiv.sum_comp p.lane.symm (fun l ↦ (x l).1)

lemma payload_start (x : Strip p) (l : p.Lane) {j} (hj : j < len x l) :
    payload x (start (len x) l + j) = (x (p.lane.symm l)).2.getLsbD j := by
  rw [payload, locate_start _ _ hj]
  simp

lemma word_inj (x y : Word) (h : x.1 = y.1)
    (b : ∀ i, i < x.1 → x.2.getLsbD i = y.2.getLsbD i) : x = y := by
  obtain ⟨_,_⟩ := x
  obtain ⟨_,_⟩ := y
  cases h
  exact congrArg (Sigma.mk _) (BitVec.eq_of_getLsbD_eq b)

lemma eq_of_payload {x y : Strip p} (h : len x = len y)
    (bit : ∀ i, i < ∑ l, len x l → payload x i = payload y i) : x = y := by
  funext l
  obtain ⟨l,rfl⟩ := p.lane.symm.surjective l
  refine word_inj _ _ (congrFun h l) (fun j hj ↦ ?_)
  have h' := h ▸ show j < len x l from hj
  rw [← payload_start _ _ hj, bit _ (start_lt _ _ hj), h, payload_start _ _ h']

lemma eq_of_block {x y : Strip p} {b}
    (t : ∑ l, len x l = b) (h : len x = len y)
    (blk : ∀ i, i < pages p b → block x i = block y i) : x = y := by
  apply eq_of_payload h
  intro i hi
  rw [t] at hi
  simpa [block,Nat.div_add_mod'] using
    congrFun (blk _ (div_lt_pages p hi)) ⟨i%p.q,Nat.mod_lt _ (q_pos p)⟩

lemma eq_len {x y : Strip p}
    (hx : ∀ l, len x l < 2^p.sbits) (hy : ∀ l, len y l < 2^p.sbits)
    (h : ∀ i, widths x i = widths y i) : len x = len y := by
  funext l
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < p.sbits
  · exact congrFun (h ⟨_,hi⟩) l
  · have ht : 2^p.sbits ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((hx l).trans_le ht), Nat.testBit_eq_false_of_lt ((hy l).trans_le ht)]


def empty (p : Params) : Strip p := fun _ ↦ nilWord

lemma widths_empty (i) : widths (empty p) i = fun _ ↦ false := by
  funext l
  simp [widths,len,empty,nilWord]

def ofPin (x : p.Bundle) : Strip p :=
  fun l ↦ ⟨p.w,x l⟩

lemma pin_total (x : p.Bundle) : ∑ l, len (ofPin x) l = p.Q := by
  change ∑ _ : Fin p.q, p.w = p.q*p.w
  simp

lemma block_ofPin_zero (j) : block (ofPin (0 : p.Bundle)) j = fun _ ↦ false := by
  funext l
  unfold block payload
  split
  · rfl
  · simp [ofPin]

def pinBlock (x : p.Bundle) (i : Fin p.w) := block (ofPin x) i

lemma pinBlock_inj : Function.Injective (pinBlock (p := p)) := by
  intro x y h
  have eq : ofPin x = ofPin y :=
    eq_of_block (pin_total _) rfl (fun i hi ↦ congrFun h ⟨_,by rwa [pages_Q] at hi⟩)
  funext l
  simpa [ofPin] using congrFun eq l

end Strip

/-- Packet pages of slot capacity m. -/
abbrev Page (m : ℕ) := (p.Port × MetaBit p) ⊕ Fin m
abbrev Payload (m : ℕ) := Page p m → p.Packet

abbrev Header := Fin (2^p.headerBits)
abbrev Field := Fin (2^p.sbits)

/-- Slot descriptor: enable, header, per-port fields (pin flag, width,
target statistic total, shift). -/
abbrev Desc := Bool × Header p × (p.Port → Bool × Field p × Field p × p.Lane)

abbrev Deck := p.Port → Strip p

namespace Desc

variable {p} (d : Desc p)

def fixed (i : p.Port) : Bool := (d.2.2 i).1
def width (i : p.Port) : ℕ := (d.2.2 i).2.1.val
def total (i : p.Port) : ℕ := (d.2.2 i).2.2.1.val
def shift (i : p.Port) : p.Low := p.lane.symm (d.2.2 i).2.2.2

def space (i) := pages p (d.width i)

def Valid (m : ℕ) : Prop := ∑ i, d.space i ≤ m

/-- Allowed port words in one local state. -/
structure Lengths (n : p.Port → p.Lane → ℕ) : Prop where
  small : ∀ i l, n i l ≤ p.wordMax
  total : ∀ i, ∑ l, n i l = d.width i
  fixed : ∀ i l, d.fixed i = true → n i l = p.w

abbrev Rows := {x : Deck p // d.Lengths (fun i ↦ Strip.len (x i))}

instance : Fintype d.Rows :=
  Fintype.ofInjective (fun x : d.Rows ↦ fun i ↦
    (⟨x.1 i, fun l ↦ by simpa [Strip.len] using x.2.small i (p.lane l),
      (Strip.total _).symm.trans (x.2.total i)⟩ : Row p (d.width i)))
    fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

variable {m : ℕ}

def pack (x : Deck p) : Payload p m
  | .inl (i,k) => if d.fixed i then fun _ ↦ false else Strip.widths (x i) k
  | .inr j =>
    (locate d.space j).elim (fun _ => false)
      (fun i ↦ Strip.block (x i) (j - start d.space i))

lemma pack_block (x : Deck p) (i j) (hj : j < d.space i)
    (hlt : start d.space i + j < m) :
    d.pack x (.inr (⟨_,hlt⟩ : Fin m)) = Strip.block (x i) j := by
  simp [pack,locate_start _ _ hj]

/-- Disabled descriptors use a trivial LUT. -/
def modeLUT (p : Params) (lut : LUT p) (enable : Bool) : LUT p :=
  if enable then lut else
    { val := fun _ _ _ ↦ 1, stat := fun _ _ _ _ ↦ 0
      val_digit := by simp, stat_le := by simp }

def factor (lut : LUT p) (x : Deck p) :=
  (modeLUT p lut d.1).localFactor d.2.1 d.total d.shift x

def idle (p : Params) : Desc p :=
  (false,0,fun _ ↦ (false,0,0,p.lane 0))

lemma idle_valid (m) : (idle p).Valid m := by
  simp [idle,Valid,space,width,pages_zero]

lemma idle_lengths : (idle p).Lengths (fun _ ↦ Strip.len (Strip.empty p)) := by
  constructor <;> simp [idle,Strip.empty,Strip.len,nilWord,width,fixed]

lemma idle_factor (lut : LUT p) (x : Deck p) : (idle p).factor lut x = 1 := by
  simp [idle,factor,modeLUT,total,LUT.localFactor]

lemma idle_pack : ((idle p).pack (fun _ ↦ Strip.empty p) : Payload p m) =
    fun _ _ ↦ false := by
  apply funext; rintro (ij|j)
  · simp [pack,Strip.widths_empty]
  · rw [pack, (locate_none ..).mpr]; rfl
    simp [idle,space,width,pages_zero]

end Desc

/-! ## Raw slot witnesses -/

namespace Raw

/-- Length vector and payload pages. -/
abbrev Input (m : ℕ) := (p.Port → p.Lane → Field p) × (Fin m → p.Packet)
abbrev Pos (m : ℕ) := Fin m × p.Lane
abbrev Lens := p.Port → p.Lane → ℕ
abbrev Address := p.Port × p.Lane × ℕ

variable {p} {m : ℕ}

def lens (x : Input p m) : Lens p := fun i l ↦ x.1 i l
def deckLens (x : Deck p) : Lens p := fun i ↦ Strip.len (x i)
def bit (x : Input p m) (pos : Pos p m) := x.2 pos.1 pos.2
def get (x : Deck p) (addr : Address p) :=
  (x addr.1 (p.lane.symm addr.2.1)).2.getLsbD addr.2.2

variable (d : Desc p)

def payload (x : Input p m) : Payload p m
  | .inl (i,k) => if d.fixed i then fun _ ↦ false else fun l ↦ (lens x i l).testBit k
  | .inr j => x.2 j

def port (pos : Pos p m) := locate d.space pos.1.val
def kpos (pos : Pos p m) (i) :=
  (pos.1.val - start d.space i) * p.q + pos.2.val

def place (n : Lens p) (pos : Pos p m) : Option (Address p) :=
  (port d pos).bind fun i ↦
    (locate (n i) (kpos d pos i)).map fun l ↦
      (i,l,kpos d pos i - start (n i) l)


lemma place_iff (n : Lens p) (pos : Pos p m) (i l j) :
    place d n pos = some (i,l,j) ↔
      port d pos = some i ∧ kpos d pos i = start (n i) l + j ∧ j < n i l := by
  simp [place,Option.bind_eq_some_iff,locate_some]
  omega

lemma place_covers (n : Lens p) (ok : d.Lengths n) (fit : d.Valid m)
    (i l j) (hj : j < n i l) :
    ∃ pos : Pos p m, place d n pos = some (i,l,j) := by
  let k := start (n i) l + j
  have page : k / p.q < d.space i :=
    div_lt_pages p ((start_lt _ _ hj).trans_eq (ok.total i))
  refine ⟨(⟨_,(start_lt _ _ page).trans_le fit⟩,
      ⟨k % p.q,Nat.mod_lt _ (q_pos p)⟩),
    (place_iff ..).mpr ⟨locate_start _ _ page, ?_, hj⟩⟩
  simpa [kpos] using Nat.div_add_mod' k p.q

lemma place_unique {n : Lens p} {x y : Pos p m} {addr}
    (hx : place d n x = some addr) (hy : place d n y = some addr) :
    x = y := by
  obtain ⟨i,l,j⟩ := addr
  rcases (place_iff ..).mp hx with ⟨ax,bx,_⟩
  rcases (place_iff ..).mp hy with ⟨ay,by',_⟩
  have lo := ((locate_some ..).mp ax).1
  have lo' := ((locate_some ..).mp ay).1
  have eq := bx.trans by'.symm
  unfold kpos at eq

  have e : x.2.val = y.2.val := by
    simpa [Nat.add_mod,Nat.mod_eq_of_lt x.2.2,Nat.mod_eq_of_lt y.2.2]
      using congrArg (· % p.q) eq
  rw [e] at eq
  have := Nat.eq_of_mul_eq_mul_right (q_pos p) (Nat.add_right_cancel eq)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext e)

/-- Agreement of payload with row encoding. -/
lemma pack_bit (x : Deck p) (pos : Pos p m) :
    d.pack x (.inr pos.1) pos.2 =
      (place d (deckLens x) pos).elim false (get x) := by
  simp only [Desc.pack,place,port]
  cases locate d.space pos.1.val with
  | none => rfl
  | some i =>
    change Strip.payload (x i) (kpos d pos i) = _
    simp only [Strip.payload,Option.bind_some,deckLens]
    cases locate (x i).len (kpos d pos i) <;> rfl

structure Ok (x : Input p m) : Prop where
  lengths : d.Lengths (lens x)
  padding : ∀ pos, place d (lens x) pos = none → bit x pos = false

/-- Raw encoding of a row assignment. -/
def encode (row : d.Rows) : Input p m :=
  (fun i l ↦ ⟨deckLens row.1 i l % 2^p.sbits, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
    fun j ↦ d.pack row.1 (.inr j))

variable (small : p.wordMax < 2^p.sbits)
include small

lemma lens_encode (row : d.Rows) :
    lens (encode (m := m) d row) = deckLens row.1 :=
  funext fun i ↦ funext fun l ↦ Nat.mod_eq_of_lt ((row.2.small i l).trans_lt small)

lemma bit_encode (row : d.Rows) (pos : Pos p m) :
    bit (encode d row) pos =
      (place d (lens (encode d (m := m) row)) pos).elim false (get row.1) := by
  rw [lens_encode _ small]
  exact pack_bit ..

lemma ok_encode (row : d.Rows) : Ok d (encode (m := m) d row) := by
  constructor
  · rw [lens_encode _ small]; exact row.2
  · intro pos h; rw [bit_encode _ small, h]; rfl

lemma payload_encode (row : d.Rows) :
    payload d (encode (m := m) d row) = d.pack row.1 := by
  apply funext
  rintro (⟨i,k⟩|j)
  · rw [payload,lens_encode _ small]; rfl
  · rfl

lemma encode_injective (fit : d.Valid m) :
    Function.Injective (encode (m := m) d) := by
  intro x y h
  have hn : deckLens x.1 = deckLens y.1 := by
    rw [← lens_encode d (m:=m) small, ← lens_encode d (m:=m) small, h]
  refine Subtype.ext (funext fun i ↦ Strip.eq_of_block (x.2.total i) (congrFun hn i) ?_)
  intro j hj
  have hlt := (start_lt _ _ (show j < d.space i from hj)).trans_le fit
  rw [← d.pack_block _ _ _ hj hlt, ← d.pack_block _ _ _ hj hlt]
  exact congrArg (fun r ↦ r.2 ⟨_,hlt⟩) h

omit small in
lemma make_word (n : ℕ) (f : ℕ → Bool) :
    ∃ w : Word, w.1 = n ∧ ∀ j, j < n → w.2.getLsbD j = f j :=
  ⟨⟨_,BitVec.ofBoolListLE ((List.range n).map f)⟩, by simp,
    by intro j hj; simp only [BitVec.getLsbD_ofBoolListLE]; simp [hj]⟩

lemma encode_reaches (x : Input p m) (ok : Ok d x) :
    ∃ row, encode d row = x := by
  let f (i l j) := decide (∃ pos, place d (lens x) pos = some (i,l,j) ∧ bit x pos)
  choose w hw hb using fun i l ↦ make_word (lens x i l) (f i l)
  let z : Deck p := fun i l ↦ w i (p.lane l)
  have hn : deckLens z = lens x := by funext i l; simp [deckLens,Strip.len,z,hw]
  let row : d.Rows := ⟨z,show d.Lengths (deckLens z) from hn.symm ▸ ok.lengths⟩
  have hn' : lens (encode d row) = lens x := (lens_encode (m:=m) d small row).trans hn
  refine ⟨row,Prod.ext (funext fun i ↦ funext fun l ↦
    Fin.ext (congrFun (congrFun hn' i) l)) ?_⟩
  suffices ∀ pos, bit (encode d row) pos = bit x pos from
    funext fun j ↦ funext fun l ↦ this (j,l)
  intro pos
  rw [bit_encode _ small, hn']
  cases hp : place d (lens x) pos with
  | none => exact (ok.padding _ hp).symm
  | some addr =>
    obtain ⟨i,l,j⟩ := addr
    have hj := ((place_iff ..).mp hp).2.2
    change (w i (p.lane (p.lane.symm l))).2.getLsbD j = _
    rw [Equiv.apply_symm_apply,hb i l j hj]
    apply Bool.eq_iff_iff.mpr
    simp only [f, decide_eq_true_eq]
    exact ⟨fun ⟨_,h,g⟩ ↦ place_unique d h hp ▸ g, fun g ↦ ⟨_,hp,g⟩⟩

end Raw
end Reflex
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
