module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Window.Window

/-!
# Slot ROM encoding

Bit atoms grouped by LUT lane. Given a (checked) raw assignment and
guessed statistics, pack by sorting and windowing. A single LUT generates
a fixed ROM (window response function) common to all slot instances;
no assumption of efficient evaluation. On checked assignments,
the product of responses is exactly the desired signed contribution,
testing also the guessed statistics.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream

open scoped Classical
open Plate Raw
open Fintype (card)

variable (p : Params)

/-- Block width in atoms. -/
def bw := hpow p.n (1-p.a/4)

abbrev Stat := p.Lane → p.Port → Field p

abbrev Head := Option (Fin p.headerBits)

abbrev Cell (m : ℕ) := (p.Lane × Head p) ⊕ ((p.Lane × p.Port) ⊕ Pos p m)

abbrev Seat := Head p ⊕ (p.Port ⊕ (p.Port × Fin p.wordMax))

def marker : Seat p := .inl none

abbrev Piece := Field p × Field p × Bool

abbrev Atom := Window.Atom p.q (Seat p) (Piece p)
abbrev Key := Window.Key p.q (bw p) (Seat p) (Piece p)

def count (m) := card (Cell p m) ⌈/⌉ bw p

abbrev Query (m) := Fin (count p m) → Key p


variable {p}

/-- What one lane needs. -/
@[ext]
structure Note (p : Params) where
  enable : Bool
  header : Header p
  arg : p.Port → Word
  stat : p.Port → Field p

namespace Note


structure Matches (n : Note p) (z : Seat p → Piece p) : Prop where
  enable : n.enable = (z (marker p)).2.2
  header (j : Fin p.headerBits) :
    n.header.val.testBit j = (z (.inl (some j))).2.2
  stat (i) : n.stat i = (z (.inr (.inl i))).2.1
  small (i) : (n.arg i).1 ≤ p.wordMax
  len (i) : (n.arg i).1 = (z (.inr (.inl i))).1.val
  bits (i) (j : Fin p.wordMax) (h : j.val < (n.arg i).1) :
    (n.arg i).2.getLsbD j.val = (z (.inr (.inr (i,j)))).2.2

lemma Matches.unique {n o : Note p} {z} (x : n.Matches z) (y : o.Matches z) : n = o := by
  refine Note.ext (x.enable.trans y.enable.symm) (Fin.ext (Nat.eq_of_testBit_eq fun j ↦ ?_))
    (funext fun i ↦ ?_) (funext fun i ↦ (x.stat i).trans (y.stat i).symm)
  · by_cases hj : j < p.headerBits
    · exact (x.header ⟨_,hj⟩).trans (y.header _).symm
    · have le := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_not_gt hj)
      rw [Nat.testBit_eq_false_of_lt (n.header.2.trans_le le),
          Nat.testBit_eq_false_of_lt (o.header.2.trans_le le)]
  · have e := (x.len i).trans (y.len i).symm
    refine Strip.word_inj _ _ e (fun j hj ↦ ?_)
    exact (x.bits i ⟨_,hj.trans_le (x.small _)⟩ hj).trans (y.bits _ _ (hj.trans_eq e)).symm


def val (n : Note p) (lut : LUT p) (l : p.Lane) : ℚ :=
  let a := Desc.modeLUT p lut n.enable
  let u := p.lane.symm l
  if ∀ i, (n.stat i).val = a.stat n.header u n.arg i then
    a.val n.header u n.arg else 0

lemma dig (n : Note p) (lut l) : Dig (n.val lut l) := by
  simp only [val]
  split
  · exact LUT.val_digit ..
  · simp

def parse (lut : LUT p) (l) (z) :=
  if h : ∃ n : Note p, n.Matches z then h.choose.val lut l else 0

lemma Matches.parse {n : Note p} {z} (x : n.Matches z) (lut l) :
    Note.parse lut l z = n.val lut l := by
  let h : ∃ n : Note p, n.Matches z := ⟨_,x⟩
  rw [Note.parse,_root_.dite_eq_left h,h.choose_spec.unique x]

end Note

/-- ROM determined by the plate LUT. -/
def rom (lut : LUT p) (k : Key p) : ℚ :=
  Window.rom (marker p) (Note.parse lut) k

lemma dig_rom (lut : LUT p) (k) : Dig (rom lut k) := by
  apply Window.dig
  intro l z
  unfold Note.parse
  split
  · exact Note.dig ..
  · simp

variable {m : ℕ} (d : Desc p)

def tr (i : p.Port) : p.Lane ≃ p.Lane :=
  p.lane.symm.trans ((Equiv.addLeft (d.shift i)).trans p.lane)


def dataAddr : Option (Address p) → Option (p.Lane × p.Port × Fin p.wordMax)
  | none => none
  | some (i,l,j) =>
    if h : j < p.wordMax then some ((tr d i).symm l, i, ⟨_,h⟩) else none

lemma dataAddr_some (a) (l i j) :
    dataAddr d a = some (l,i,j) ↔ a = some (i,tr d i l,j.val) := by
  constructor
  · rcases a with _ | ⟨i',l',j'⟩
    · simp [dataAddr]
    rw [dataAddr]
    split
    · intro h; cases h; simp
    · simp
  · rintro rfl
    simp [dataAddr]

def loc (x : Input p m) : Cell p m → Option (p.Lane × Seat p)
  | .inl (l,j) => some (l, .inl j)
  | .inr (.inl (l,i)) => some (l, .inr (.inl i))
  | .inr (.inr pos) =>
    (dataAddr d (place d (lens x) pos)).map fun (l,i,j) ↦ (l,.inr (.inr (i,j)))

def piece (x : Input p m) (s : Stat p) : Cell p m → Piece p
  | .inl (_,j) => (0,0, j.elim d.1 (fun i ↦ d.2.1.val.testBit i))
  | .inr (.inl (l,i)) => (x.1 i (tr d i l), s l i, false)
  | .inr (.inr pos) => (0,0,bit x pos)

def atom (x : Input p m) (s : Stat p) (c : Cell p m) : Atom p :=
  Window.encode (marker p) (loc d x c) (piece d x s c)

lemma loc_linear (x : Input p m) (c c') (z)
    (h : loc d x c = some z) (h' : loc d x c' = some z) : c = c' := by
  rcases c with ⟨a,b⟩|⟨a,b⟩|pos <;> rcases c' with ⟨a',b'⟩|⟨a',b'⟩|pos' <;>
    simp [loc,Option.map_eq_some_iff,dataAddr_some] at h h' ⊢

  all_goals try obtain ⟨_,_,_,hp,h⟩ := h
  all_goals try obtain ⟨_,_,_,hp',h'⟩ := h'
  all_goals try subst z
  all_goals try cases h
  all_goals try cases h'
  all_goals first | simp | exact place_unique d hp hp'


def note (row : d.Rows) (s : Stat p) (l : p.Lane) : Note p :=
  { enable := d.1
    header := d.2.1
    arg := fun i ↦ row.1 i (p.lane.symm (tr d i l))
    stat := s l }

structure Bounds (p : Params) : Prop where
  small : p.wordMax < 2^p.sbits
  stat : p.statMax < 2^p.sbits
  seats : card (Seat p) ≤ bw p

lemma rendered (row : d.Rows) (s : Stat p) (u : Bounds p) (valid : d.Valid m)
    (l z) (h : ∀ c a, loc d (encode (m:=m) d row) c = some (l,a) →
      z a = piece d (encode d row) s c) : (note d row s l).Matches z := by
  constructor
  · rw [marker,h (.inl (l,none)) _ rfl]; rfl
  · intro j; rw [h (.inl (l,some j)) _ rfl]; rfl
  · intro i; rw [h (.inr (.inl (l,i))) _ rfl]; rfl
  · exact fun i ↦ row.2.small i _
  · intro i; rw [h (.inr (.inl (l,i))) _ rfl]
    exact congrFun (congrFun (lens_encode (m:=m) d u.small row).symm i) _
  · intro i j hj
    obtain ⟨pos,hp⟩ := place_covers d (deckLens row.1) row.2 valid i (tr d i l) j hj
    rw [h (.inr (.inr pos))]
    · change _ = bit (encode d row) pos
      rw [bit_encode _ u.small,lens_encode _ u.small,hp]; rfl
    · rw [loc,lens_encode _ u.small,(dataAddr_some ..).mpr hp]; rfl


structure Sorter (p : Params) (m : ℕ) where
  run : (Cell p m → Atom p) → Fin (card (Cell p m)) → Atom p
  spec (x) : Monotone (fun j ↦ (run x j).1) ∧
    ∃ e : _ ≃ Cell p m, ∀ j, run x j = x (e j)

variable (sort : Sorter p m)

def query (x : Input p m) (s : Stat p) : Query p m :=
  fun i ↦ Window.atBlock _ (marker p) (sort.run (atom d x s)) i.val

def wt (lut : LUT p) (query : Query p m) : ℚ :=
  ∏ i, rom lut (query i)

lemma wt_query (row : d.Rows) (s : Stat p) (u : Bounds p) (valid : d.Valid m)
    (lut : LUT p) :
    wt lut (query d sort (encode d row) s) =
      ∏ l, (note d row s l).val lut l := by
  have wp : 0 < bw p := Nat.pow_pos (by decide)
  refine Window.transport _ _ _ u.seats wp _ _
    (loc_linear d _) (fun l ↦ ⟨.inl (l,none),rfl⟩)
    (sort.spec (atom d (encode d row) s)) ?_ _ _ ?_
  · rw [mul_comm, ← ceilDiv_le_iff_le_mul wp]
    exact le_rfl
  · exact fun l z h ↦ (rendered d row s u valid _ _ h).parse ..

def Tot (s : Stat p) := ∀ i, ∑ l, (s l i).val = d.total i

variable (lut : LUT p) (row : d.Rows)


lemma sum_note (u : Bounds p) :
    (∑ s, if Tot d s then ∏ l, (note d row s l).val lut l else 0) =
      d.factor lut row.1 := by
  let table := Desc.modeLUT p lut d.1
  let arg (l) (i) := row.1 i (d.shift i + l)
  let z l := table.stat d.2.1 l (arg l)
  let v l := table.val d.2.1 l (arg l)
  let σ : Stat p := fun l i ↦ ⟨z (p.lane.symm l) i, (table.stat_le ..).trans_lt u.stat⟩
  have per (s) (l) : (note d row s l).val lut l =
      if ∀ i, (s l i).val = z (p.lane.symm l) i then v (p.lane.symm l) else 0 := by
    simp [Note.val,note,tr,v,z,arg,table]
  rw [Fintype.sum_eq_single σ]
  · have h : Tot d σ ↔ ∀ i, ∑ l, z l i = d.total i := by
      simp [Tot,σ]
      exact forall_congr' fun i ↦ by
        rw [Equiv.sum_comp p.lane.symm (fun l ↦ z l i)]
    rw [if_congr h rfl rfl]
    simp only [per,σ, implies_true, ↓reduceIte]
    rw [Equiv.prod_comp]
    rfl
  · intro s hs
    simp only [per]
    split
    · by_contra hn
      apply hs
      exact funext fun l ↦ funext fun i ↦ Fin.ext
        (by
          have h := Finset.prod_ne_zero_iff.mp hn l (Finset.mem_univ _)
          split at h
          · rename_i g; exact g i
          · contradiction)
    · rfl


/-- Exposed slot pins: descriptor, packet assignment, query window keys. -/
abbrev Pins (p : Params) (m : ℕ) := Desc p × Payload p m × Query p m

def tensor (r : Pins p m) : ℚ :=
  ∑ x, ∑ s, if Ok r.1 x ∧ Tot r.1 s ∧ payload r.1 x = r.2.1 ∧
    query r.1 sort x s = r.2.2 then 1 else 0

lemma correct (u : Bounds p) (valid : d.Valid m) (pages : Payload p m) :
    (∑ q : Query p m, tensor sort (d,pages,q) * wt lut q) =
    ∑ row : d.Rows, if d.pack row.1 = pages then d.factor lut row.1 else 0 := by
  let g (x : Input p m) :=
    ∑ s, if Ok d x ∧ Tot d s ∧ payload d x = pages then
      wt lut (query d sort x s) else 0
  trans ∑ x, g x
  · simp only [tensor,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; unfold g
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_eq_single (query d sort x s)]
    · simp
    · intro q h; simp [Ne.symm h]
  · symm
    refine Fintype.sum_of_injective _ (encode_injective d u.small valid) _ _ ?_ ?_
    · intro x h
      have : ¬Ok d x := fun ok ↦ h (encode_reaches d u.small x ok)
      simp [g,this]
    · intro row
      by_cases h : d.pack row.1 = pages
      · simp [g,ok_encode d u.small,payload_encode d u.small,h,
          wt_query d sort _ _ u valid,sum_note d lut _ u]
      · simp [g,payload_encode d u.small,h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream
