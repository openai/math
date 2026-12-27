module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.ReflTier
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Allocation operations: fiber ranks, cyclic edges, dispersion,
partial allocation into bins. With tier-calculus prices for planning.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open Function Compress
open scoped Classical

namespace Reflex

variable {I J K α : Type} [Fintype I] [Fintype J]

/-- Load of bin k. -/
def load (f : I → K) (k : K) : ℕ := ∑ i, if f i = k then 1 else 0

lemma load_sum [DecidableEq K] (f : I → K) (k : K) :
    load f k = ∑ i, if f i = k then 1 else 0 := by
  unfold load
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> rfl

lemma load_card [DecidableEq K] (f : I → K) (k : K) :
    load f k = Fintype.card {i // f i = k} := by
  rw [Fintype.card_subtype,load_sum,← Finset.sum_filter]
  simp

lemma load_le (f : I → K) (k : K) : load f k ≤ Fintype.card I :=
  (load_card ..).trans_le (Fintype.card_subtype_le ..)

def rank (f : I → K) (i : I) : ℕ := ∑ j with num j < num i ∧ f j = f i, 1

lemma rank_sum [DecidableEq K] (f : I → K) (i : I) :
    rank f i = ∑ j, if num j < num i ∧ f j = f i then 1 else 0 := by
  rw [rank,Finset.sum_filter]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> rfl


lemma rank_lt (f : I → K) (i : I) : rank f i < load f (f i) := by
  rw [rank_sum,load_sum]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i,Finset.mem_univ _,by simp⟩
  by_cases h : f j = f i <;> simp [h]
  split <;> decide

lemma rank_strict {f : I → K} {i j} (h : f i = f j) (l : num i < num j) :
    rank f i < rank f j := by
  rw [rank_sum,rank_sum,h]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i,Finset.mem_univ _,by simp [l,h]⟩
  split
  next g => rw [_root_.ite_eq_left (And.intro (g.1.trans l) g.2)]
  next => exact Nat.zero_le _

lemma rank_inj {f : I → K} {i j} (h : f i = f j) (e : rank f i = rank f j) : i = j := by
  rcases lt_trichotomy (num i) (num j) with g | g | g
  · exact ((rank_strict h g).ne e).elim
  · exact num_inj g
  · exact ((rank_strict h.symm g).ne e.symm).elim

lemma rank_exists (f : I → K) (k : K) {n} (h : n < load f k) : ∃ i, f i = k ∧ rank f i = n := by
  let g : {i // f i = k} → Fin (load f k) := fun i ↦ ⟨rank f i, by simpa [i.2] using rank_lt f i⟩
  have b : Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j e ↦ Subtype.ext (rank_inj (i.2.trans j.2.symm) (congrArg Fin.val e)), by simp [load_card]⟩

  obtain ⟨i,e⟩ := b.2 ⟨n,h⟩
  exact ⟨_,i.2,congrArg Fin.val e⟩

/-! ### Cyclic edges within fibers -/

def after (f : I → K) (i : I) :=
  if rank f i + 1 < load f (f i) then rank f i + 1 else 0

lemma after_lt (f : I → K) (i : I) : after f i < load f (f i) := by
  have := rank_lt f i
  unfold after
  split <;> omega

def shift (f : I → K) (i : I) := (rank_exists f (f i) (after_lt f i)).choose

lemma shift_key (f : I → K) (i : I) : f (shift f i) = f i :=
  (rank_exists f (f i) (after_lt f i)).choose_spec.1

lemma shift_rank (f : I → K) (i : I) : rank f (shift f i) = after f i :=
  (rank_exists f (f i) (after_lt f i)).choose_spec.2

lemma shift_bij (f : I → K) : Bijective (shift f) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  have key : f i = f j := by rw [← shift_key f i,e,shift_key f j]
  have g : after f i = after f j := by rw [← shift_rank, e,shift_rank]
  have hi := rank_lt f i; have hj := rank_lt f j
  unfold after at g
  rw [key] at hi g
  apply rank_inj key
  split_ifs at g <;> omega

lemma shift_connected (f : I → K) (k) (z : I → α)
    (h : ∀ i, f i = k → z i = z (shift f i))
    {i j} (hi : f i = k) (hj : f j = k) : z i = z j := by
  obtain ⟨t,a,b⟩ := rank_exists f k (n := 0) (by rw [← hi]; exact (Nat.zero_le _).trans_lt (rank_lt ..))
  have aux (n : ℕ) (i) (hi : f i = k) (e : rank f i = n) : z t = z i := by
    induction n generalizing i with
    | zero => rw [rank_inj (a.trans hi.symm) (b.trans e.symm)]
    | succ n ih =>
      have l : n+1 < load f k := by rw [← hi, ← e]; exact rank_lt ..
      obtain ⟨j,hj,r⟩ := rank_exists f k (Nat.lt_of_succ_lt l)
      have s : shift f j = i :=
        rank_inj ((shift_key ..).trans (hj.trans hi.symm)) (by
          rw [shift_rank,e,after,r,hj,_root_.ite_eq_left l])
      rw [ih j hj r,h j hj,s]
  exact (aux _ _ hi rfl).symm.trans (aux _ _ hj rfl)

/-! ### Weighted dispersion -/

variable {n : ℕ}

def rota (hn : 0 < n) (f : I → K) (i : I) : Fin n := ⟨rank f i % n,Nat.mod_lt _ hn⟩


lemma rota_bound [Fintype K] (hn : 0 < n) (f : I → K) (w : K → ℕ) (u : Fin n) :
    n * (∑ i, if rota hn f i = u then w (f i) else 0) ≤
      (∑ i, w (f i)) + n * (∑ k, w k) := by
  let g i := (f i,rota hn f i)
  have aux (k) : n * load g (k,u) ≤ load f k + n := by
    have ht i (hi : g i = (k,u)) : rank f i/n < load f k/n+1 := by
      have h := rank_lt f i
      rw [show f i = k from congrArg Prod.fst hi] at h
      exact Nat.lt_succ_of_le (Nat.div_le_div_right h.le)
    let r : {i // g i = (k,u)} → Fin (load f k/n+1) := fun i ↦ ⟨_,ht _ i.2⟩
    have inj : Injective r := by
      intro i j e
      have p := i.2.trans j.2.symm
      have a : rank f i/n = rank f j/n := congrArg Fin.val e
      have b : rank f i%n = rank f j%n := congrArg (fun x ↦ x.2.val) p
      refine Subtype.ext (rank_inj (congrArg Prod.fst p) ?_)
      rw [← Nat.div_add_mod (rank f i) n, a,b,Nat.div_add_mod]
    have l : load g (k,u) ≤ load f k/n+1 := by
      rw [load_card]
      simpa using Fintype.card_le_of_injective _ inj
    exact (Nat.mul_le_mul_left n l).trans (by
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le ..) _)

  have eg : (∑ k, load g (k,u) * w k) = ∑ i, if rota hn f i = u then w (f i) else 0 := by
    simp_rw [load_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [g,ite_mul,ite_and]
  have ef : (∑ k, load f k * w k) = ∑ i, w (f i) := by
    simp_rw [load_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  rw [← eg, ← ef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [← mul_assoc, ← add_mul]
    exact Nat.mul_le_mul_right _ (aux k)

/-! ### Partial allocation -/

/-- Partial inverse: use when fibers have at most one output. -/
def back {I J : Type} (f : I → Option J) (j : J) :=
  if h : ∃ i, f i = some j then some h.choose else none

lemma back_some {I J : Type} {f : I → Option J} {j i} (e : back f j = some i) :
    f i = some j := by
  unfold back at e
  split at e
  next h => cases e; exact h.choose_spec
  · cases e

lemma back_iff {I J : Type} {f : I → Option J} {j}
    (h : ∀ i i', f i = some j → f i' = some j → i = i') (i) :
    back f j = some i ↔ f i = some j := by
  refine ⟨back_some, fun e ↦ ?_⟩
  have ex : ∃ i, f i = some j := ⟨i,e⟩
  rw [back,_root_.dite_eq_left ex,h _ _ ex.choose_spec e]


namespace Alloc

variable (f : I → Option K) (bin : J → K)

def Fits : Prop := ∀ k, load f (some k) ≤ load bin k

/-- Match request for bin by rank. -/
def put (i : I) : Option J :=
  if h : ∃ j, f i = some (bin j) ∧ rank f i = rank bin j then some h.choose else none

/-- Receiving table. -/
def get : J → Option I := back (put f bin)

lemma put_some {i j} (h : put f bin i = some j) :
    f i = some (bin j) ∧ rank f i = rank bin j := by
  unfold put at h
  split at h
  next e => cases h; exact e.choose_spec
  · cases h

lemma get_iff (j i) : get f bin j = some i ↔ put f bin i = some j := by
  apply back_iff
  intro i i' hi hi'
  obtain ⟨a,b⟩ := put_some _ _ hi
  obtain ⟨a',b'⟩ := put_some _ _ hi'
  exact rank_inj (a.trans a'.symm) (b.trans b'.symm)

lemma get_unique {j j' i} (h : get f bin j = some i) (h' : get f bin j' = some i) : j = j' := by
  rw [get_iff] at h h'
  exact Option.some.inj (h.symm.trans h')

lemma get_bin {j i} (h : get f bin j = some i) : f i = some (bin j) :=
  (put_some _ _ ((get_iff ..).mp h)).1

variable {f bin}

lemma Fits.cover (h : Fits f bin) {i k} (e : f i = some k) :
    ∃ j, get f bin j = some i := by
  have l := rank_lt f i
  rw [e] at l
  obtain ⟨j,a,b⟩ := rank_exists _ _ (l.trans_le (h k))

  have g : ∃ j, f i = some (bin j) ∧ rank f i = rank bin j :=
    ⟨j, by rwa [a], b.symm⟩
  exact ⟨_,(get_iff ..).mpr (by rw [put,_root_.dite_eq_left g])⟩

lemma Fits.key (h : Fits f bin) (i) : (put f bin i).map bin = f i := by
  cases e : put f bin i with
  | some j => exact (put_some _ _ e).1.symm
  | none =>
    cases g : f i with
    | none => rfl
    | some k =>
      obtain ⟨j,a⟩ := h.cover g
      rw [get_iff,e] at a
      cases a

end Alloc
end Reflex

/-! ### Prices -/

namespace Compress.Source

open Reflex
variable {Ω I J K : Type} {b : Board} {s : Source b Ω} {t : ℕ}
variable [Fintype I] [Finite K] {x : Ω → I → K}


lemma Reg.rank (h : s.Reg t x)
    (si : Nat.card I ≤ b.L := by board_size) (sk : Nat.card K ≤ b.L := by board_size) :
    s.Amt (t+2) 2 (fun ω ↦ Reflex.rank (x ω)) := by
  let : LinearOrder I := LinearOrder.lift' num num_inj
  exact ((s.numeral 1).segmented h).up

lemma Reg.rota {n} (h : s.Reg t x) (hn : 0 < n)
    (sn : n ≤ b.L := by board_size)
    (si : Nat.card I ≤ b.L := by board_size) (sk : Nat.card K ≤ b.L := by board_size) :
    s.Reg (t+10) (fun ω ↦ Reflex.rota hn (x ω)) := by
  have val := (h.rank.mod (s.numeral n)).got
  have dst := Got.index (x := fun ω ↦ Reflex.rota hn (x ω)) val
  exact dst.up

lemma Reg.load_self (h : s.Reg t x)
    (si : Nat.card I ≤ b.L := by board_size) (sk : Nat.card K ≤ b.L := by board_size) :
    s.Amt (t+12) 8 (fun ω i ↦ Reflex.load (x ω) (x ω i)) := by
  have rank := h.rank
  let : LinearOrder I := LinearOrder.lift' (fun i ↦ OrderDual.toDual (num i))
    (fun _ _ e ↦ num_inj e)
  have r := (s.numeral 1).segmented h
  refine (((rank.add r).add (s.numeral 1)).cong ?_).up
  intro ω i
  rw [rank_sum,Finset.sum_filter,load_sum]
  conv_lhs =>
    arg 2
    rw [show 1 = ∑ j : I, if j = i then (1:ℕ) else 0 by simp]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [show j < i ↔ num i < num j from Iff.rfl]
  by_cases e : j = i
  · simp [e]
  have ne : num j ≠ num i := fun g ↦ e (num_inj g)
  by_cases g : x ω j = x ω i <;> simp [e,g]
  split_ifs <;> omega

lemma Reg.after (h : s.Reg t x)
    (si : Nat.card I ≤ b.L := by board_size) (sk : Nat.card K ≤ b.L := by board_size) :
    s.Got (t+22) (fun ω ↦ Reflex.after (x ω)) := by
  have r := h.rank.add (s.numeral 1)
  exact (((r.branch (s.numeral 0) (r.lt h.load_self)).cong (fun _ _ ↦ by simp [Reflex.after])).got).up

lemma Reg.shift (h : s.Reg t x)
    (si : Nat.card I ≤ b.L := by board_size) (sk : Nat.card K ≤ b.L := by board_size) :
    s.Reg (t+30) (fun ω ↦ Reflex.shift (x ω)) := by
  have xg := h.guess I I
  have a := s.guess_y I I
  refine (solve _ ((xg.gather a).got.pair (xg.rank.gather a).got)
    (xg.got.pair xg.after) ?_).up
  intro ω j
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨u,v⟩
    exact funext fun i ↦ rank_inj
      ((num_inj (congrFun u i)).trans (shift_key _ _).symm)
      ((congrFun v i).trans (shift_rank _ _).symm)
  · rintro rfl
    exact ⟨funext fun i ↦ congrArg num (shift_key _ _),funext fun i ↦ shift_rank _ _⟩


lemma Reg.allocate [Fintype J] {y : Ω → I → Option K}
    (h : s.Reg t y) (bin : J → K) (fit : ∀ ω, Alloc.Fits (y ω) bin)
    (si : Nat.card I ≤ b.W 16500 := by board_size)
    (sj : Nat.card J ≤ b.W 16500 := by board_size)
    (sk : Nat.card K ≤ b.W 16500 := by board_size) :
    s.Reg (t+25) (fun ω ↦ Alloc.get (y ω) bin) := by
  have hp : s.Reg (t+15) (fun ω ↦ Alloc.put (y ω) bin) := by
    let snd (o : Option J) := o.elim 0 (Reflex.rank bin)
    have k := h.got.zip (h.rank.branch (s.numeral 0) (h.test Option.isSome)).got
    refine (Got.parse (fun o ↦ (num (o.map bin),snd o)) (k.cong ?_) ?_ ?_).up
    rotate_left
    · rintro (_|i) (_|j) e
      · rfl
      · cases num_inj (congrArg Prod.fst e)
      · cases num_inj (congrArg Prod.fst e)
      · exact congrArg some (rank_inj (Option.some.inj (num_inj (congrArg Prod.fst e)))
          (congrArg Prod.snd e))
    · refine Fits.mono (Fits.pair ((Board.fits_num (b := b) (α := Option K) (by board_size)).pull _) (Fits.nat ?_))
        (Board.H2_le_H4 b)
      rintro (_|j)
      · exact Nat.pow_pos (by decide)
      · exact ((rank_lt _ _).trans_le (load_le ..)).trans
          ((Board.card_as_nat (by board_size)).trans_lt b.bits)
    · intro ω
      funext i
      rw [(fit ω).key]
      congr 1

      rw [← (fit ω).key i]
      cases e : Alloc.put (y ω) bin i
      · rfl
      · exact (Alloc.put_some _ _ e).2
  exact (hp.inverse_partial _ (fun _ _ _ ↦ (Alloc.get_iff ..).symm)).up

end Compress.Source
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
