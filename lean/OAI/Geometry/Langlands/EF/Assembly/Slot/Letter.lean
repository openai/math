module

public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Geometry.Langlands.EF.Assembly.Slot.API
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Prefixes and linear row numbering
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

variable {ι : Type} [Finite ι]

def start (key len : ι → ℕ) (i : ι) :=
  ∑ᶠ u, if key u < key i then len u else 0

variable (key len : ι → ℕ)

private lemma start_step (i : ι) (f : ι → ℕ) (h : ∀ u, key u ≤ key i → len u ≤ f u) :
    start key len i + len i ≤ ∑ᶠ u, f u := by
  classical
  let := Fintype.ofFinite ι
  have t : len i = ∑ u : ι, if u = i then len i else 0 := by simp
  rw [t,start,finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases e : u = i
  · simpa [e] using h i le_rfl
  · rw [ite_eq_right e, add_zero]; split
    · exact h _ (by omega)
    · exact Nat.zero_le _

lemma start_final (i : ι) :
    start key len i + len i ≤ ∑ᶠ u, len u :=
  start_step _ _ i _ (fun _ _ => le_rfl)

lemma start_gap {i j : ι} (e : key i < key j) :
    start key len i + len i ≤ start key len j :=
  start_step _ _ i _ (fun _ h => le_of_eq (ite_eq_left (lt_of_le_of_lt h e)).symm)

lemma start_unique (inj : Function.Injective key) {i j : ι}
    (h : start key len i < start key len j + len j)
    (h' : start key len j < start key len i + len i) : i = j := by
  rcases lt_trichotomy (key i) (key j) with e|e|e
  · exact False.elim ((start_gap key len e).not_gt h')
  · exact inj e
  · exact False.elim ((start_gap key len e).not_gt h)

/-- Piecewise addresses bijective onto the full interval. -/
def tile (inj : Function.Injective key) : (Σ i, Fin (len i)) ≃ Fin (∑ᶠ i, len i) :=
  Equiv.ofBijective (fun x => ⟨start key len x.1 + x.2.val,
    lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (start_final ..)⟩) (by
      let := Fintype.ofFinite ι
      rw [Fintype.bijective_iff_injective_and_card]
      constructor
      · rintro ⟨i,x⟩ ⟨j,y⟩ e
        simp at e
        cases start_unique key len inj (i := i) (j := j) (by omega) (by omega)
        cases Fin.ext (Nat.add_left_cancel e)
        rfl
      · simp [finsum_eq_sum_of_fintype])

variable {s : Scale}

def rowword (r : Row s) : BitVec (s.n^4) :=
  bits.symm (fun i => bits (r i) ())

def rank (r : Row s) := (rowword r).toNat

lemma rank_lt (r : Row s) : rank r < s.P := by
  rw [s.P_eq]; exact BitVec.isLt _

lemma rank_inj : Function.Injective (rank (s := s)) := by
  intro a b e
  have p := bits.symm.injective (show rowword a = rowword b from BitVec.eq_of_toNat_eq e)
  funext i
  apply bits.injective
  funext u
  cases u
  exact congrFun p i

lemma card_row : Fintype.card (Row s) = s.P := by
  simp [Row, Face, ZMod.card, s.P_eq]

def places : Row s ≃ Fin s.P :=
  Equiv.ofBijective (fun r => ⟨rank r, rank_lt _⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => rank_inj (congrArg (@Fin.val s.P) e), by rw [card_row,Fintype.card_fin]⟩)

def blocks (n : ℕ) : Row s × Fin n ≃ Fin (s.P * n) :=
  (places.prodCongr (.refl _)).trans finProdFinEquiv

lemma pair_address {a b : ℕ} (p : Fin a × Fin b) :
    (finProdFinEquiv p).val = p.1.val * b + p.2.val := by
  simp [finProdFinEquiv,mul_comm,add_comm]

lemma blocks_val {n} (r : Row s) (k : Fin n) :
    (blocks n (r,k)).val = rank r * n + k.val :=
  pair_address (places r,k)

abbrev Tape := ℕ → Bool

def tape {n} (c : Fin n → Chunk s) (i : ℕ) : Bool :=
  if h : i < n * s.Q then
    let p := finProdFinEquiv.symm (⟨i,h⟩ : Fin (n * s.Q))
    c p.1 p.2
  else false

lemma tape_apply {n} (c : Fin n → Chunk s) (p : Fin n) (b : Fin s.Q) :
    tape c (p.val*s.Q+b.val) = c p b := by
  rw [← pair_address (p,b), tape, dite_eq_left (Fin.isLt _)]
  simp only [Fin.eta, Equiv.symm_apply_apply]

lemma chunk_lt {n p} (h : p < n) (b : Fin s.Q) : p * s.Q + b.val < n * s.Q := by
  let a : Fin n := ⟨p,h⟩
  rw [← pair_address (a,b)]
  exact Fin.isLt _

def cut (n : ℕ) (y : Tape) (p : Fin n) (b : Fin s.Q) := y (p.val * s.Q + b.val)

lemma chunk_induction {n} (R : ℕ → Prop) (h : ∀ p : Fin n, ∀ b : Fin s.Q, R (p.val*s.Q+b.val))
    (i : ℕ) (hi : i < n*s.Q) : R i := by
  let p := finProdFinEquiv.symm (⟨i,hi⟩ : Fin (n*s.Q))
  simpa only [p,Equiv.apply_symm_apply] using show R (finProdFinEquiv p).val from pair_address p ▸ h p.1 p.2

lemma tape_cut (n) (y : Tape) : ∀ i < n*s.Q, tape (cut (s := s) n y) i = y i :=
  chunk_induction _ fun _ _ => tape_apply ..

end OAI.Geometry.Langlands.EF.Assembly.Slot

/-!
## Edge codec
-/

namespace OAI.Geometry.Langlands.EF.Assembly.Slot

open Page

namespace Letters

variable {s : Scale}

abbrev front (s : Scale) := s.P * s.n^5

lemma room (h : Specs s) (w) : front s + w ≤ need s w * s.Q := by
  rw [add_comm, need]
  apply le_of_lt
  exact (Nat.div_lt_iff_lt_mul h.q).mp (Nat.lt_succ_self _)

def head (y : Tape) (r : Row s) : Mark s :=
  bits.symm (fun (b : Fin (s.n^5)) => y (rank r * s.n^5 + b.val))

def extent (y : Tape) (r : Row s) := (head y r).toNat

def line (y : Tape) (r : Row s) :=
  front s + start rank (extent y) r

structure Good (s : Scale) (w : ℕ) (y : Tape) : Prop where
  short (r : Row s) : extent y r ≤ s.b^80
  length : (∑ᶠ r : Row s, extent y r) = w
  blank : ∀ i, front s + w ≤ i → i < need s w * s.Q → y i = false

def Good.result {w y} (g : Good s w y) (r : Row s) : RString s :=
  ⟨⟨_, (g.short r).trans_lt (Nat.lt_succ_self _)⟩, fun b => y (line y r + b.val)⟩

open Classical in
def read (s : Scale) (w) (y : Tape) :=
  if g : Good s w y then some g.result else none

lemma head_bits (y : Tape) (r : Row s) (b : Fin (s.n^5)) :
    bits (head y r) b = y (blocks _ (r,b)).val := by
  rw [head, Equiv.apply_symm_apply,blocks_val]

variable (x : Row s → RString s)

abbrev span (r) := (x r).1.val
abbrev length := ∑ᶠ r, span x r
def entries := tile rank (span x) rank_inj

def write (i : ℕ) : Bool :=
  if a : i < front s then
    let p := (blocks (s.n^5)).symm (⟨i,a⟩ : Fin (front s))
    bits (BitVec.ofNat (s.n^5) (span x p.1)) p.2
  else if b : i - front s < length x then
    let d := (entries x).symm ⟨_,b⟩
    (x d.1).2 d.2
  else false

private lemma page (p : Row s × Fin (s.n^5)) :
    write x (blocks _ p).val = bits (BitVec.ofNat (s.n^5) (span x p.1)) p.2 := by
  rw [write, dite_eq_left (blocks _ p).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]

private lemma text (d : Σ r, Fin (span x r)) :
    write x (front s + (entries x d).val) = (x d.1).2 d.2 := by
  rw [write,dite_eq_right (by omega), dite_eq_left (by rw [Nat.add_sub_cancel_left]; exact Fin.isLt _)]
  apply congrArg (fun d : Σ r, Fin (span x r) => (x d.1).2 d.2)
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (Nat.add_sub_cancel_left ..)

private lemma blank (i) (hi : front s + length x ≤ i) : write x i = false := by
  rw [write, dite_eq_right (by omega), dite_eq_right (by omega)]

variable {w : ℕ} {y : Tape}

private lemma writes (g : Good s w y) :
    ∀ i < need s w * s.Q, y i = write g.result i := by
  let x := g.result
  intro i hi
  change y i = write x i
  have len : length x = w := g.length
  by_cases a : i < front s
  · obtain ⟨⟨r,k⟩,e⟩ := (blocks (s := s) (s.n^5)).surjective (⟨i,a⟩ : Fin (front s))
    rw [← show (blocks _ (r,k)).val = i from congrArg Fin.val e, page, ← head_bits y]
    change _ = bits (BitVec.ofNat _ (head y r).toNat) _
    simp
  by_cases b : i < front s + w
  · obtain ⟨⟨r,k⟩,e⟩ := (entries x).surjective
      (⟨i-front s,by omega⟩ : Fin (length x))
    have : front s + (entries x ⟨r,k⟩).val = i := by rw [e]; exact Nat.add_sub_of_le (by omega)
    rw [← this, text]
    change y (front s + (start rank (extent y) r + k.val)) = y (line y r + k.val)
    rw [line,add_assoc]
  rw [g.blank i (by omega) hi, blank x i (by omega)]

private lemma eq_string (x z : RString s) (e : x.1.val = z.1.val)
    (a : ∀ i j, i.val = j.val → x.2 i = z.2 j) : x = z := by
  rcases x with ⟨⟨l,_⟩,u⟩
  rcases z with ⟨⟨m,_⟩,v⟩
  cases e
  cases show u = v from funext fun i => a i i rfl
  rfl

lemma law (h : Specs s) : read s w y = some x ↔
    length x = w ∧ ∀ i < need s w * s.Q, y i = write x i := by
  constructor
  · rw [read]
    split
    · rename_i g; rintro e; cases e
      exact ⟨g.length,writes g⟩
    · simp
  rintro ⟨len, wr⟩
  have fit (r) : span x r ≤ s.b^80 := Nat.lt_succ_iff.mp (x r).1.isLt
  have e : extent y = span x := by
    funext r
    have a : head y r = BitVec.ofNat _ (span x r) := by
      apply bits.injective
      funext k
      rw [head_bits,wr,page]
      exact (blocks _ (r,k)).isLt.trans_le ((Nat.le_add_right ..).trans (room h w))
    rw [extent,a,BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((fit r).trans_lt h.lens)]
  have g : Good s w y :=
    ⟨fun r => e.symm ▸ fit r, by rw [e]; exact len,
      fun i a b => by rw [wr i b, blank x i (len.symm ▸ a)]⟩
  rw [read,dite_eq_left g, Option.some.injEq]
  funext r
  apply eq_string _ _ (congrFun e r)
  intro i j hij
  change y (line y r + i.val) = _
  have adr : line y r + i.val = front s + (entries x ⟨r,j⟩).val := by
    rw [hij,line,e,add_assoc]; rfl
  rw [adr,wr,text]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (entries x ⟨r,j⟩).isLt _) (by change _ + length x ≤ _; rw [len]; exact room h w)

lemma respect (h : Specs s) (w : ℕ) (y z : Tape)
    (p : ∀ i < need s w * s.Q, y i = z i) : read s w y = read s w z := by
  have e (x) : read s w y = some x ↔ read s w z = some x := by
    rw [law x h, law x h]
    exact and_congr_right fun _ => ⟨fun a i b => (p i b).symm.trans (a i b),
      fun a i b => (p i b).trans (a i b)⟩
  exact Option.ext e

end Letters

variable {s : Scale}

def Specs.codec (h : Specs s) : Codec s where
  pkt := ((blocks s.f).trans (finCongr (Nat.div_mul_cancel h.pkt).symm)).trans finProdFinEquiv.symm
  decode w c := Letters.read s w (tape c)
  lengths _ _ x ok := ((Letters.law x h).mp ok).1
  lossless w x len := by
    refine ⟨cut _ (Letters.write x), (Letters.law x h).mpr ⟨len,tape_cut _ _⟩, ?_⟩
    intro c p
    funext i b
    rw [cut,← tape_apply c, ((Letters.law x h).mp p).2 _ (chunk_lt i.isLt b)]

lemma pkt_val (h : Specs s) (r : Row s) (b : Fin s.f) :
    (h.codec.pkt (r,b)).1.val * s.Q + (h.codec.pkt (r,b)).2.val = rank r * s.f + b.val := by
  rw [← pair_address, ← blocks_val]
  unfold Specs.codec
  dsimp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  rfl

end OAI.Geometry.Langlands.EF.Assembly.Slot
