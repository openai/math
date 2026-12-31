module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.PenRel
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Frequency tiles and repetition

Matrix units supplied by tiling a single marker aperture. A corner
operation on the bottom tile can be repeated on each tile, giving
an operation on the whole space. Alternative to reversing frequencies;
the applications can work with markers in one orientation only.

Used for:
* synthesis of translation units on global windows;
* synthesis of operators acting on selected sectors.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v

/-- Parameters for tiling a marker. -/
structure Tile where
  x : ℕ
  count : ℕ
  w : ℝ
  pos : 0 < w
  total : count * w = aperture x

namespace Tile

variable (T : Tile)

theorem count_pos : 0 < T.count := by
  by_contra! h
  have e : T.count = 0 := Nat.eq_zero_of_le_zero h
  exact (aperture_pos T.x).ne (by simpa only [e,Nat.cast_zero,zero_mul] using T.total)

def lo (i : ℕ) : ℝ := i * T.w
def hi (i : ℕ) : ℝ := T.lo i + T.w

theorem lo_nonneg (i : ℕ) : 0 ≤ T.lo i := mul_nonneg (Nat.cast_nonneg _) T.pos.le

theorem lo_le_hi (i : ℕ) : T.lo i ≤ T.hi i := le_add_of_nonneg_right T.pos.le

theorem lo_mono : Monotone T.lo := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) T.pos.le

theorem lo_succ (i : ℕ) : T.lo (i+1) = T.hi i := by
  rw [hi,lo,lo,Nat.cast_add_one,add_mul,one_mul]

theorem hi_le_lo {i j : ℕ} (h : i < j) : T.hi i ≤ T.lo j :=
  (T.lo_succ i).symm.trans_le (T.lo_mono h)

theorem fits {i : ℕ} (h : i < T.count) : FitsMark T.x (T.lo i) T.w :=
  ⟨T.lo_nonneg i,T.pos.le,(T.hi_le_lo h).trans_eq T.total⟩

theorem le_aperture : T.w ≤ aperture T.x :=
  le_trans (le_add_of_nonneg_left (T.lo_nonneg 0)) (T.fits T.count_pos).2.2

variable {A : Type} {S : Type u} [Ring S]

section
variable (op : ℕ → Nib A → S)

/-- Bottom (initial) tile. -/
def e [Zero A] : S := op T.x (.read 0 T.w)

/-- Projector onto tile i. -/
def clip [Zero A] (i : ℕ) : S :=
  op T.x (.read 0 (T.hi i)) - op T.x (.read 0 (T.lo i))

/-- Place bottom tile in tile i. -/
def send [Zero A] (i : ℕ) : S :=
  op T.x (.put (T.lo i) T.w) * T.e op

/-- Take tile i down to bottom tile. -/
def recv [Zero A] [One A] (i : ℕ) : S :=
  op T.x (.read 1 T.w) * T.clip op i

/-- Repeat the bottom-tile operation on each tile. -/
def repeatOp [Zero A] [One A] (s : S) : S :=
  ∑ i ∈ Finset.range T.count, T.send op i * s * T.recv op i

theorem map_repeatOp [Zero A] [One A] {R : Type v} [Ring R]
    (f : S →+* R) (s : S) :
    f (T.repeatOp op s) = T.repeatOp (fun x n => f (op x n)) (f s) := by
  simp only [repeatOp,send,recv,e,clip,map_sum,map_mul,map_sub]

end

variable [Zero A] [One A] {op : ℕ → Nib A → S} (hp : PenRel op)
include hp

theorem clip_idem (i : ℕ) : T.clip op i * T.clip op i = T.clip op i := by
  simp only [clip,sub_mul,mul_sub,hp.nest,min_self,min_eq_left (T.lo_le_hi i),
    min_eq_right (T.lo_le_hi i),sub_self,sub_zero]

theorem clip_orthog {i j : ℕ} (h : i ≠ j) : T.clip op i * T.clip op j = 0 := by
  rcases h.lt_or_gt with h | h
  · have h := T.hi_le_lo h
    have h₁ := (T.lo_le_hi i).trans h
    simp only [clip,sub_mul,mul_sub,hp.nest,min_eq_left h, min_eq_left h₁,
      min_eq_left (h.trans (T.lo_le_hi j)), min_eq_left (h₁.trans (T.lo_le_hi j)), sub_self]
  · have h := T.hi_le_lo h
    have h₁ := (T.lo_le_hi j).trans h
    simp only [clip,sub_mul,mul_sub,hp.nest,min_eq_right h,min_eq_right h₁,
      min_eq_right (h.trans (T.lo_le_hi i)), min_eq_right (h₁.trans (T.lo_le_hi i)), sub_self]

theorem sum_clip : ∑ i ∈ Finset.range T.count, T.clip op i = 1 := by
  have H (n : ℕ) :
      ∑ i ∈ Finset.range n, T.clip op i = op T.x (.read 0 (T.lo n)) := by
    induction n with
    | zero =>
      rw [lo,Nat.cast_zero,zero_mul,hp.bot _ _ le_rfl,Finset.range_zero,Finset.sum_empty]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,lo_succ,clip,add_sub_cancel]
  rw [H,lo,hp.top _ _ T.total.ge]

theorem e_idem : T.e op * T.e op = T.e op := hp.cross ..

theorem send_e (i : ℕ) : T.send op i * T.e op = T.send op i := by
  rw [send,mul_assoc,T.e_idem hp]

theorem e_recv (i : ℕ) : T.e op * T.recv op i = T.recv op i := by
  rw [recv,e,← mul_assoc,hp.cross]

theorem clip_send {i : ℕ} (hi : i < T.count) :
    T.clip op i * T.send op i = T.send op i := by
  rw [send,clip,Tile.hi,← mul_assoc,hp.clip_put (T.fits hi)]

theorem send_recv {i : ℕ} (hi : i < T.count) :
    T.send op i * T.recv op i = T.clip op i := by
  rw [send,mul_assoc,T.e_recv hp]
  exact hp.put_read_clip (T.fits hi)

theorem recv_send {i : ℕ} (hi : i < T.count) :
    T.recv op i * T.send op i = T.e op := by
  rw [recv,mul_assoc,T.clip_send hp hi,send,e,← mul_assoc,hp.read_put (T.fits hi),hp.cross]

theorem recv_send_zero {i j : ℕ} (hj : j < T.count) (h : i ≠ j) :
    T.recv op i * T.send op j = 0 := by
  rw [recv,mul_assoc,← T.clip_send hp hj,
    ← mul_assoc (T.clip op i),T.clip_orthog hp h,zero_mul,mul_zero]

theorem repeat_send {i : ℕ} (hi : i < T.count) (s : S) :
    T.repeatOp op s * T.send op i = T.send op i * s * T.e op := by
  rw [repeatOp,Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [mul_assoc,T.recv_send hp hi]
  · intro j _ hji
    rw [mul_assoc,T.recv_send_zero hp hi hji,mul_zero]

/-- Columns via send detect equality. -/
theorem eq_of_send {a b : S}
    (h : ∀ i < T.count, a * T.send op i = b * T.send op i) : a = b := by
  suffices a * 1 = b * 1 by simpa only [mul_one] using this
  rw [← T.sum_clip hp,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [← T.send_recv hp hi,← mul_assoc,h i hi,mul_assoc]

/-- Composition law in the corner. -/
theorem repeat_mul (s t : S) :
    T.repeatOp op s * T.repeatOp op t = T.repeatOp op (s * T.e op * t) := by
  refine T.eq_of_send hp fun i hi => ?_
  rw [mul_assoc,T.repeat_send hp hi,T.repeat_send hp hi,
    ← mul_assoc,← mul_assoc,T.repeat_send hp hi]
  simp only [mul_assoc]

theorem repeat_scalar {s c : S} (h : s * T.e op = c * T.e op)
    (hc : ∀ n, Commute c (op T.x n)) :
    T.repeatOp op s = c := by
  refine T.eq_of_send hp fun i hi => ?_
  have hcs : Commute c (T.send op i) := (hc _).mul_right (hc _)
  rw [T.repeat_send hp hi,mul_assoc,h,← mul_assoc,← hcs.eq,mul_assoc,T.send_e hp]

theorem repeat_mul_eq_one {s t : S} (h : s * T.e op * t = T.e op) :
    T.repeatOp op s * T.repeatOp op t = 1 := by
  rw [T.repeat_mul hp,h]
  exact T.repeat_scalar hp (by rw [T.e_idem hp,one_mul]) (fun _ => Commute.one_left _)

end Tile

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
