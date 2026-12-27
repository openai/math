module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Slot
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Order

/-!
# Windowing a lookup stream

Atoms labelled by a group and seat. For each group we want some ROM score computed
from its (small) set of atoms. To pack the lookups, arrange all atoms in group order;
make overlapping windows of three blocks. The ROM evaluates the groups with a
marker in the middle block; it can read all their atoms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Window

open scoped Classical
open Fintype (card)

variable {q : ℕ} {Seat : Type} [Fintype Seat] {Piece : Type}

/-- Group index, 0 = unused, seat rank, data. -/
abbrev Atom (q : ℕ) (Seat Piece : Type) [Fintype Seat] :=
  Fin (q+1) × Fin (card Seat) × Piece

def encode (defaultSeat : Seat) (loc : Option (Fin q × Seat)) (piece : Piece) :
    Atom q Seat Piece :=
  (loc.elim 0 (fun p ↦ p.1.succ), Fintype.equivFin _ (loc.elim defaultSeat Prod.snd), piece)

def Shows (x : Atom q Seat Piece) (l : Fin q) (s : Seat) :=
  x.1 = l.succ ∧ x.2.1 = Fintype.equivFin _ s

lemma encode_shows (m : Seat) (loc : Option (Fin q × Seat)) (p : Piece) (l s) :
    Shows (encode m loc p) l s ↔ loc = some (l,s) := by
  rcases loc with _|⟨l',s'⟩ <;> simp [Shows,encode,(Fin.succ_ne_zero _).symm]

variable [Inhabited Piece]

abbrev Key (q w : ℕ) (Seat Piece : Type) [Fintype Seat] :=
  Fin 3 → Fin w → Atom q Seat Piece

variable {w : ℕ}

def Has (marker : Seat) (k : Key q w Seat Piece) (l : Fin q) :=
  ∃ b, Shows (k 1 b) l marker

def read (k : Key q w Seat Piece) (l : Fin q) (s : Seat) : Piece :=
  if h : ∃ p : Fin 3 × Fin w, Shows (k p.1 p.2) l s then
    (k h.choose.1 h.choose.2).2.2 else default

def rom (marker : Seat) (f : Fin q → (Seat → Piece) → ℚ) (k : Key q w Seat Piece) : ℚ :=
  ∏ l, if Has marker k l then f l (read k l) else 1

lemma dig (marker : Seat) {f : Fin q → (Seat → Piece) → ℚ} (h : ∀ l d, Dig (f l d))
    (k : Key q w Seat Piece) : Dig (rom marker f k) := by
  apply Dig.prod
  intro i
  split
  · exact h ..
  · simp

variable {n : ℕ}

def index (n t : ℕ) (r : Fin 3) (b : Fin w) : Option (Fin n) :=
  let i := (t+r.val-1) * w + b
  if h : t+r.val ≠ 0 ∧ i < n then some ⟨i,h.2⟩ else none

lemma index_iff (i : Fin n) (t : ℕ) (r : Fin 3) (b : Fin w) :
    index n t r b = some i ↔ i.val / w + 1 = t+r.val ∧ i.val % w = b := by
  unfold index
  dsimp
  constructor
  · split
    · rintro h
      cases h
      have wp : 0 < w := by omega
      dsimp only
      rw [mul_comm, Nat.mul_add_div wp, Nat.div_eq_of_lt b.2,Nat.mul_add_mod,Nat.mod_eq_of_lt b.2]
      omega
    · simp
  · rintro ⟨h,h'⟩
    have e : (t+r.val-1)*w + b.val = i.val := by
      rw [← h, Nat.add_sub_cancel, ← h', Nat.div_add_mod']
    rw [_root_.dite_eq_left ⟨by rw [← h]; simp,by rw [e]; exact i.2⟩]
    exact congrArg some (Fin.ext e)

variable (w) (m : Seat) (a : Fin n → Atom q Seat Piece)

/-- Grab window at block t. -/
def atBlock (t : ℕ) : Key q w Seat Piece :=
  fun r b ↦ (index n t r b).elim (encode m none default) a

lemma shows_block {t} {r} {b} {l s}
    (h : Shows (atBlock w m a t r b) l s) :
    ∃ i, index n t r b = some i ∧ Shows (a i) l s := by
  unfold atBlock at h
  cases e : index n t r b with
  | none => simp [e,encode_shows] at h
  | some i => exact ⟨i,rfl,by simpa [e] using h⟩

variable (linear : ∀ i j l s, Shows (a i) l s → Shows (a j) l s → i = j)
include linear

lemma has_marker {j : Fin n} {l} (hj : Shows (a j) l m) (t : ℕ) (hw : 0 < w) :
    Has m (atBlock w m a t) l ↔ j.val / w = t := by
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨i,e,g⟩ := shows_block _ _ _ h
    rw [← linear i j _ _ g hj]
    exact Nat.add_right_cancel ((index_iff ..).mp e).1
  · rintro rfl
    refine ⟨⟨_,Nat.mod_lt j.val hw⟩, ?_⟩
    rw [atBlock,(index_iff j ..).mpr ⟨rfl,rfl⟩]; exact hj


variable (mono : Monotone fun i ↦ (a i).1) (seats : card Seat ≤ w) (hw : 0 < w)
include mono seats hw

omit [Inhabited Piece] in
lemma close {i j : Fin n} {l : Fin q} (hi : (a i).1 = l.succ) (hj : (a j).1 = l.succ) :
    j.val / w ≤ i.val / w + 1 := by
  have h : (Finset.Icc i j).card ≤ card Seat := by
    rw [← Finset.card_univ]
    let decode k := (Fintype.equivFin Seat).symm (a k).2.1
    have key (k) (hk : k ∈ Finset.Icc i j) : Shows (a k) l (decode k) := by
      obtain ⟨u,v⟩ := Finset.mem_Icc.mp hk
      exact ⟨le_antisymm ((mono v).trans_eq hj) (hi.symm.trans_le (mono u)), by simp [decode]⟩
    exact Finset.card_le_card_of_injOn decode (fun _ _ ↦ Finset.mem_univ _) fun k hk k' hk' e ↦
      linear k k' l _ (key k hk) (by rw [e]; exact key k' hk')
  rw [Fin.card_Icc] at h
  rw [← Nat.add_div_right _ hw]
  exact Nat.div_le_div_right (by omega)

lemma read_at {i j : Fin n} {l : Fin q} {s} (hi : Shows (a i) l s)
    (hj : (a j).1 = l.succ) :
    read (atBlock w m a (j.val / w)) l s = (a i).2.2 := by
  have cu := close w a linear mono seats hw hi.1 hj
  have cl := close w a linear mono seats hw hj hi.1
  let t := j.val / w
  change read (atBlock w m a t) _ _ = _
  unfold read
  split
  · rename_i h
    obtain ⟨i',e,g⟩ := shows_block _ _ _ h.choose_spec
    have e' := linear _ _ _ _ g hi
    rw [atBlock,e.trans (congrArg some e')]
    rfl
  · rename_i h
    exfalso
    apply h
    refine ⟨(⟨i.val/w+1-t, by unfold t; omega⟩, ⟨_,Nat.mod_lt i.val hw⟩),?_⟩
    rw [atBlock,(index_iff i ..).mpr ⟨by dsimp; unfold t; omega,rfl⟩]
    exact hi

lemma prod_rom {b : ℕ} (cover : n ≤ b * w)
    (marked : ∀ l, ∃ j, Shows (a j) l m)
    (f : Fin q → (Seat → Piece) → ℚ) (value : Fin q → ℚ)
    (sound : ∀ l note, (∀ i s, Shows (a i) l s → note s = (a i).2.2) →
      f l note = value l) :
    (∏ t : Fin b, rom m f (atBlock w m a t.val)) = ∏ l, value l := by
  unfold rom
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro l _
  obtain ⟨j,hj⟩ := marked l
  rw [Fintype.prod_eq_single
    (⟨_,(Nat.div_lt_iff_lt_mul hw).mpr (j.2.trans_le cover)⟩ : Fin b)]
  · rw [_root_.ite_eq_left ((has_marker _ _ _ linear hj _ hw).mpr rfl)]
    exact sound _ _ fun _ _ hi ↦ read_at _ _ _ linear mono seats hw hi hj.1
  · intro t ht
    rw [_root_.ite_eq_right]
    exact fun h ↦ ht (Fin.ext ((has_marker _ _ _ linear hj _ hw).mp h).symm)

omit linear mono

theorem transport {I : Type} (loc : I → Option (Fin q × Seat)) (piece : I → Piece)
    (lin : ∀ i j p, loc i = some p → loc j = some p → i = j)
    (marked : ∀ l, ∃ j, loc j = some (l,m))
    (reorder : Monotone (fun i ↦ (a i).1) ∧
      ∃ e : Fin n ≃ I, ∀ i, a i = encode m (loc (e i)) (piece (e i)))
    {b : ℕ} (cover : n ≤ b*w)
    (f : Fin q → (Seat → Piece) → ℚ) (value : Fin q → ℚ)
    (sound : ∀ l note, (∀ i s, loc i = some (l,s) → note s = piece i) →
      f l note = value l) :
    (∏ t : Fin b, rom m f (atBlock w m a t.val)) = ∏ l, value l := by
  obtain ⟨ha,e,h⟩ := reorder
  have shows (i l s) : Shows (a i) l s ↔ loc (e i) = some (l,s) := by rw [h,encode_shows]
  refine prod_rom w m a ?_ ha seats hw cover ?_ _ _ ?_
  · exact fun _ _ _ _ hi hj ↦ e.injective
      (lin _ _ _ ((shows ..).mp hi) ((shows ..).mp hj))
  · intro l
    obtain ⟨i,hi⟩ := marked l
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,(shows ..).mpr hi⟩
  · intro l note hh
    refine sound _ _ (fun i s hi ↦ ?_)
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hh _ _ ((shows ..).mpr hi),h]
    rfl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Window
