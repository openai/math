module
public import OAI.Geometry.Langlands.EF.Assembly.Dispatch
public import Mathlib.Data.Nat.Pairing

/-!
# Ticketing from page demands

The labels of cells and the post numbers on active tickets match,
with no repetitions. Includes handling the unused bus tail.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

namespace Post
open Bus

def stamp (a i : ℕ) := Nat.pair a i + 1

private lemma stamp_inj {a b i j : ℕ} :
    stamp a i = stamp b j ↔ a = b ∧ i = j :=
  Nat.add_right_cancel_iff.trans Nat.pair_eq_pair

def label : Coord s m p → ℕ
  | .inl (q,j) => stamp (q.val + 2) j.val
  | .inr (b,j) => stamp b.toNat j.val

private lemma label_ne (q : Coord s m p) : label q ≠ 0 := by cases q <;> simp [label, stamp]

private lemma bit_inj {a b : Bool} : a.toNat = b.toNat → a = b := by
  cases a <;> cases b <;> decide

lemma label_inj : Function.Injective (label (s := s) (m := m) (p := p)) := by
  rintro (⟨q,j⟩|⟨b,j⟩) (⟨q',j'⟩|⟨b',j'⟩) e <;> rw [label, label, stamp_inj] at e
  · rw [Fin.ext (Nat.add_right_cancel e.1), Fin.ext e.2]
  · have := b'.toNat_le; omega
  · have := b.toNat_le; omega
  · rw [bit_inj e.1, Fin.ext e.2]

variable (d : Desc s)

def band : Source s p → ℕ
  | .empty => 0
  | .pin q => q.val + 2
  | .tap _ b => b.toNat

def base : Source s p → ℕ
  | .empty | .pin _ => 0
  | .tap e _ => start d e

def mark (u : Source s p) (j : ℕ) := stamp (band u) (base d u + j)

def offset (p : ℕ) (v : Node s) := Strip.start (vols d p v)

def piece (p : ℕ) (v : Node s) (k : ℕ) (i : Port s) :=
  if offset d p v i ≤ k ∧ k < offset d p v i + vols d p v i then
    mark d (d.src p v i) (k - offset d p v i)
  else 0

private lemma loc_lt {v i j} (h : j < vols d p v i) :
    offset d p v i + j < raw d p v :=
  (Nat.add_lt_add_left h _).trans_le (Strip.bound _ _)

variable {d}

private lemma tailroom (t : Tail d B) : total d ≤ B := by
  rw [← t.sum_pad]; omega

private lemma ends {e j} (h : j < length d e) : start d e + j < total d :=
  (Nat.add_lt_add_left h _).trans_le (Strip.bound _ _)

private lemma mark_not_pad {u : Source s p} {j k} (h : j < amt d u) (hk : total d ≤ k) :
    mark d u j ≠ stamp 0 k := by
  rw [mark, Ne, stamp_inj]
  cases u with
  | empty => exact ((Nat.not_lt_zero _) h).elim
  | pin q => simp [band]
  | tap e => exact fun eq => ((ends (e := e) h).trans_le hk).ne eq.2

private lemma mark_inj {u u' : Source s p} {j j'}
    (h : j < amt d u) (h' : j' < amt d u') (e : mark d u j = mark d u' j') :
    u = u' ∧ j = j' := by
  rw [mark,mark,stamp_inj] at e
  cases u <;> cases u' <;> simp only [amt, Nat.not_lt_zero, band, base, zero_add] at h h' e
  · exact ⟨congrArg _ (Fin.ext (Nat.add_right_cancel e.1)),e.2⟩
  · rename_i b; have := b.toNat_le; omega
  · rename_i b _; have := b.toNat_le; omega
  · obtain ⟨rfl,rfl⟩ := Strip.unique _ h h' e.2
    rw [bit_inj e.1]; trivial

private lemma src_inj {bud} (h : d.Valid p bud) {v v' i i' j}
    (hj : j < vols d p v i) (e : d.src p v i = d.src p v' i') :
    (v,i) = (v',i') := by
  unfold vols at hj
  cases a : d.src p v i with
  | empty => rw [a] at hj; exact ((Nat.not_lt_zero _) hj).elim
  | pin q => exact h.pin q _ _ a (e.symm.trans a)
  | tap q b =>
    have pq : 0 < d.len q := Nat.pos_of_ne_zero fun z => by simp [a,amt,length,z] at hj
    exact (h.tap q b pq).unique a (e.symm.trans a)

variable (t : Tail d (bus s m))

def amount (t : Tail d (bus s m)) (p : ℕ) (v : Node s) := raw d p v + t.pad v

def code (t : Tail d (bus s m)) (p : ℕ) (v : Node s) (k : ℕ) :=
  if k < raw d p v then ∑ᶠ i, piece d p v k i
  else if k < amount t p v then stamp 0 (t.begin v + (k - raw d p v))
  else 0

private lemma port_code {v i j} (h : j < vols d p v i) :
    code t p v (offset d p v i + j) = mark d (d.src p v i) j := by
  classical
  rw [code, ite_eq_left (loc_lt d h), finsum_eq_sum_of_fintype, Finset.sum_eq_single i]
  · rw [piece, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · intro i' _ ne
    rw [piece, ite_eq_right]
    rintro ⟨a,b⟩
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le a
    exact ne (Strip.unique (vols d p v) (show k < vols d p v i' by omega) h e.symm).1
  · exact fun h => False.elim (h (Finset.mem_univ _))

private lemma pad_code (p : ℕ) {v j} (h : j < t.pad v) :
    code t p v (raw d p v + j) = stamp 0 (t.begin v + j) := by
  unfold code amount
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

private lemma code_off {v k} (h : ¬ k < amount t p v) : code t p v k = 0 := by
  rw [code, ite_eq_right (by unfold amount at h; omega), ite_eq_right h]

private lemma cover {v k} (h : k < amount t p v) :
    (∃ i j, j < vols d p v i ∧ k = offset d p v i + j) ∨
    (∃ j, j < t.pad v ∧ k = raw d p v + j) := by
  by_cases l : k < raw d p v
  · exact .inl (Strip.cover _ l)
  · unfold amount at h
    exact .inr ⟨k - raw d p v, by omega, by omega⟩

private lemma code_inj {bud} (val : d.Valid p bud) {v k v' k'}
    (h : k < amount t p v) (h' : k' < amount t p v')
    (e : code t p v k = code t p v' k') : v = v' ∧ k = k' := by
  have lo (w j) : total d ≤ t.begin w + j := by unfold Tail.begin; omega
  rcases cover t h with ⟨i,j,a,rfl⟩|⟨j,a,rfl⟩ <;>
    rcases cover t h' with ⟨i',j',b,rfl⟩|⟨j',b,rfl⟩
  · rw [port_code t a, port_code t b] at e
    obtain ⟨eq,rfl⟩ := mark_inj a b e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (src_inj val a eq)
    exact ⟨rfl,rfl⟩
  · rw [port_code t a, pad_code t p b] at e
    exact (mark_not_pad a (lo _ _) e).elim
  · rw [pad_code t p a, port_code t b] at e
    exact (mark_not_pad b (lo _ _) e.symm).elim
  · rw [pad_code t p a, pad_code t p b, stamp_inj, Tail.begin, Tail.begin] at e
    obtain ⟨rfl,rfl⟩ := Strip.unique _ a b (by omega)
    exact ⟨rfl,rfl⟩

private lemma suffix_bound {v j} (h : j < t.pad v) : t.begin v + j < bus s m := by
  have := Strip.bound t.pad v
  have := t.sum_pad
  unfold Tail.begin
  omega

private lemma pad_label (p : ℕ) {v j} (h : j < t.pad v) :
    ∃ q : Coord s m p, label q = code t p v (raw d p v + j) ∧
      ∀ (c : Codec s) z b, stream c.pkt z b q = get b (t.begin v + j) := by
  rw [pad_code t p h]
  refine ⟨.inr (false, ⟨_,suffix_bound t h⟩), rfl, fun _ _ _ => ?_⟩
  rw [Bus.get, dite_eq_left (suffix_bound t h)]; rfl

private lemma port_label {v i j} (h : j < vols d p v i) :
    ∃ q : Coord s m p, label q = code t p v (offset d p v i + j) ∧
      ∀ (c : Codec s) z b, stream c.pkt z b q = grab d c z b (d.src p v i) j := by
  rw [port_code t h]
  unfold vols at h
  generalize d.src p v i = u at *
  cases u with
  | empty => exact ((Nat.not_lt_zero _) h).elim
  | pin r =>
    rw [amt] at h
    refine ⟨.inl (r, ⟨j,h⟩), ?_, fun _ _ _ => ?_⟩
    · simp [label, mark, band, base]
    · simp [grab,h,stream]
  | tap r b =>
    have lt : start d r + j < bus s m := (ends h).trans_le (tailroom t)
    refine ⟨.inr (b, ⟨_,lt⟩), rfl, fun _ _ _ => ?_⟩
    simp [grab,Bus.get,lt,stream]

variable (l : Buckets s m p)

def cellLabel (l : Buckets s m p) (x : Cell s l.bins) := label (l.map x)

lemma cellLabel_inj : Function.Injective (cellLabel l) :=
  label_inj.comp l.map.injective

open Classical in
def lookup (l : Buckets s m p) (n : ℕ) :=
  if h : ∃ x, cellLabel l x = n then some h.choose else none

lemma lookup_spec {x n} : lookup l n = some x ↔ cellLabel l x = n := by
  unfold lookup
  split
  · rename_i h
    rw [Option.some.injEq, ← (cellLabel_inj l).eq_iff, h.choose_spec, eq_comm]
  · rename_i h
    exact iff_of_false (by simp) (fun e => h ⟨_,e⟩)

def issue (t : Tail d (bus s m)) (l : Buckets s m p) : Manifest s l.bins where
  demand := amount t p
  header := ficha d p
  ticket x := lookup l (code t p x.1 x.2.val)

private lemma lookup_label (q : Coord s m p) :
    lookup l (label q) = some (l.map.symm q) :=
  (lookup_spec l).mpr (by simp [cellLabel])

private lemma off {v k} (h : ¬ k < amount t p v) : lookup l (code t p v k) = none := by
  cases e : lookup l (code t p v k)
  · rfl
  · exact (label_ne _ (((lookup_spec l).mp e).trans (code_off t h))).elim

private lemma lit {v k} : (lookup l (code t p v k)).isSome ↔ k < amount t p v := by
  by_cases h : k < amount t p v
  · obtain ⟨q,e⟩ : ∃ q, label q = code t p v k := by
      rcases cover t h with ⟨i,j,a,rfl⟩|⟨j,a,rfl⟩
      · obtain ⟨q,e,_⟩ := port_label t a
        exact ⟨q,e⟩
      · obtain ⟨q,e,_⟩ := pad_label t p a
        exact ⟨q,e⟩
    simp [← e, lookup_label, h]
  · simp [off t l h,h]

variable (fit : Fits d) (bounds : ∀ v, size s 0 ≤ amount t p v ∧ amount t p v ≤ maxSize s)

include bounds in
private lemma buf (v k) (z) :
    (issue t l).buffer l v z k =
      ((lookup l (code t p v k)).map (z ∘ l.map)).getD (Bus.zero s) := by
  unfold Manifest.buffer Manifest.read
  split
  · rfl
  · rw [off t l (by have := bounds v; omega)]
    rfl

include fit bounds

lemma valid {bud} (h : d.Valid p bud) : (issue t l).Valid where
  fits := bounds
  total v := (fit.total_eq p v).trans_le (Nat.le_add_right ..)
  modes v i w := by
    change (ficha d p v).mode i = _ → _
    rw [fit.mode_eq]
    cases d.src p v i <;> simp only [mode]
    · rintro ⟨⟩
    · rintro ⟨⟩
    · split
      · rintro ⟨⟩
      · rintro ⟨⟩
        exact h.small _
  active x := Bool.eq_iff_iff.mpr ((lit t l).trans (decide_eq_true_iff).symm)
  unique x y c a b := by
    obtain ⟨e,e'⟩ := code_inj t h
      ((lit t l).mp (Option.isSome_iff_exists.mpr ⟨c,a⟩))
      ((lit t l).mp (Option.isSome_iff_exists.mpr ⟨c,b⟩))
      (((lookup_spec l).mp a).symm.trans ((lookup_spec l).mp b))
    exact Prod.ext e (Fin.ext e')

lemma serves : Serves l d (issue t l) where
  fits := fit
  header _ := rfl
  payload := by
    refine ⟨t, fun c z b v => ⟨?_,?_,?_⟩⟩
    · intro i j h
      obtain ⟨q,e,g⟩ := port_label t h
      rw [buf t l bounds, ← offset, ← e, lookup_label]
      simpa using g c z b
    · intro j h
      obtain ⟨q,e,g⟩ := pad_label t p h
      rw [buf t l bounds, ← e, lookup_label]
      simpa using g c z b
    · intro k h
      rw [buf t l bounds, off t l (Nat.not_lt.mpr h)]; rfl

end Post
end OAI.Geometry.Langlands.EF.Assembly
