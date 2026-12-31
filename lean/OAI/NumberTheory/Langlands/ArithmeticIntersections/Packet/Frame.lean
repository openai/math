module

public import OAI.NumberTheory.Langlands.MatVec
public import OAI.NumberTheory.Langlands.CutsModel

/-!
# Coordinate frames

An untyped array has coordinates indexed by keys; frames give a finite
array of coordinates. The stack part of keys supports binary direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Key

/-- Add a bit to the stack. -/
def pushBit (i : Fin 2) (k : Key) : Key :=
  (k.1, fun n => Nat.casesOn n i k.2)

def bit (k : Key) : Fin 2 := k.2 0

def pop (k : Key) : Key := (k.1, fun n => k.2 (n+1))

@[simp] theorem bit_pushBit (i : Fin 2) (k : Key) : bit (pushBit i k) = i := rfl
@[simp] theorem pop_pushBit (i : Fin 2) (k : Key) : pop (pushBit i k) = k := rfl

theorem pushBit_pop (k : Key) : pushBit (bit k) (pop k) = k := by
  apply Prod.ext
  · rfl
  · funext n
    cases n <;> rfl

@[simp] theorem pushBit_inj {i j : Fin 2} {k l : Key} :
    pushBit i k = pushBit j l ↔ i = j ∧ k = l := by
  constructor
  · intro h; exact ⟨congrArg bit h, congrArg pop h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[elab_as_elim] theorem cases {motive : Key → Prop}
    (left : ∀ k, motive (pushBit 0 k))
    (right : ∀ k, motive (pushBit 1 k))
    (k : Key) : motive k := by
  rw [← pushBit_pop k]
  rcases (show bit k = 0 ∨ bit k = 1 by omega) with h|h
  · rw [h]; exact left _
  · rw [h]; exact right _

end Key

/-- Choose coordinates to be used for placing an array. -/
structure Frame (a : Mat) where
  emb : Idx a ↪ Key

namespace Frame

open Key
variable {a b : Mat}

instance : CoeFun (Frame a) (fun _ => Idx a → Key) := ⟨fun e => e.emb⟩

@[ext] theorem ext {e f : Frame a} (h : ∀ i, e i = f i) : e = f := by
  have : e.emb = f.emb := DFunLike.ext _ _ h
  cases e; cases f; cases this; rfl

theorem injective (e : Frame a) : Function.Injective e := e.emb.injective

def range (e : Frame a) : Set Key := Set.range e

theorem mem_range (e : Frame a) (i) : e i ∈ e.range := ⟨i, rfl⟩

theorem finite_range (e : Frame a) : e.range.Finite := Set.finite_range _

/-- A singleton coordinate. -/
def single (k : Key) : Frame Mat.one :=
  ⟨⟨fun _ => k, fun _ _ _ => Subsingleton.elim ..⟩⟩

@[simp] theorem single_apply (k : Key) (i) : single k i = k := rfl
@[simp] theorem range_single (k : Key) : (single k).range = {k} :=
  Set.range_const

/-- The frame of a finite block of keys. -/
def keys (K : Finset Key) : Frame (Mat.keys K) :=
  ⟨⟨@Subtype.val Key (· ∈ K), Subtype.val_injective⟩⟩

@[simp] theorem range_keys (K : Finset Key) : (keys K).range = K :=
  Set.ext fun _ => ⟨by rintro ⟨⟨_, h⟩, rfl⟩; exact h, fun h => ⟨⟨_, h⟩, rfl⟩⟩

def pairAux (e : Frame a) (f : Frame b) : Idx (bip a b) → Key :=
  Mat.bipCases (motive := fun _ => Key) (fun i => pushBit 0 (e i)) (fun j => pushBit 1 (f j))

/-- Paired frame for the direct sum. -/
def pair (e : Frame a) (f : Frame b) : Frame (bip a b) :=
  ⟨⟨pairAux e f, by
    intro i j h
    cases i using Mat.bipCases <;> cases j using Mat.bipCases <;>
      obtain ⟨h, h'⟩ := pushBit_inj.mp h
    · exact congrArg _ (e.injective h')
    · cases h
    · cases h
    · exact congrArg _ (f.injective h')⟩⟩

variable {e : Frame a} {f : Frame b}

@[simp] theorem pair_left (i) : e.pair f (Mat.left i) = pushBit 0 (e i) := rfl
@[simp] theorem pair_right (j) : e.pair f (Mat.right j) = pushBit 1 (f j) := rfl

@[simp] theorem left_mem_pair {k : Key} :
    pushBit 0 k ∈ (e.pair f).range ↔ k ∈ e.range := by
  constructor
  · rintro ⟨i, h⟩
    cases i using Mat.bipCases
    · rw [pair_left, pushBit_inj] at h
      exact ⟨_, h.2⟩
    · rw [pair_right, pushBit_inj] at h; cases h.1
  · rintro ⟨i, rfl⟩
    exact ⟨Mat.left i, rfl⟩

@[simp] theorem right_mem_pair {k : Key} :
    pushBit 1 k ∈ (e.pair f).range ↔ k ∈ f.range := by
  constructor
  · rintro ⟨i, h⟩
    cases i using Mat.bipCases
    · rw [pair_left, pushBit_inj] at h; cases h.1
    · rw [pair_right, pushBit_inj] at h
      exact ⟨_, h.2⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Mat.right i, rfl⟩

end Frame

/-- Concrete points of the untyped array for a predicate system. -/
def Pt (S : PP Mat) := Key → S.model.El Mat.one

namespace Pt
variable {S : PP Mat}

instance : CoeFun (Pt S) (fun _ => Key → S.model.El Mat.one) := ⟨fun x => x⟩

instance : AddCommGroup (Pt S) := inferInstanceAs (AddCommGroup (Key → S.model.El Mat.one))

@[simp] theorem zero_apply (k : Key) : (0 : Pt S) k = 0 := rfl
@[simp] theorem add_apply (x y : Pt S) (k : Key) : (x + y) k = x k + y k := rfl
@[simp] theorem neg_apply (x : Pt S) (k : Key) : (-x) k = -x k := rfl
@[simp] theorem sub_apply (x y : Pt S) (k : Key) : (x - y) k = x k - y k := rfl

@[ext] theorem ext {x y : Pt S} (h : ∀ k, x k = y k) : x = y := funext h

open Key

/-- Binary pairing in the array; projections compute definitionally. -/
def pair (x y : Pt S) : Pt S :=
  fun k => if bit k = 0 then x (pop k) else y (pop k)

def fst (x : Pt S) : Pt S := fun k => x (pushBit 0 k)

def snd (x : Pt S) : Pt S := fun k => x (pushBit 1 k)

@[simp] theorem fst_pair (x y : Pt S) : (pair x y).fst = x := rfl
@[simp] theorem snd_pair (x y : Pt S) : (pair x y).snd = y := rfl

@[simp] theorem pair_eta (x : Pt S) : pair x.fst x.snd = x := by
  apply ext; intro k
  cases k using Key.cases <;> rfl

theorem pair_ext {x y : Pt S} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  rw [← pair_eta x, h₁, h₂, pair_eta]

theorem pair_eq_iff {x y z : Pt S} :
    pair x y = z ↔ x = z.fst ∧ y = z.snd :=
  ⟨fun h => ⟨congrArg fst h, congrArg snd h⟩, fun h => pair_ext h.1 h.2⟩

@[simp] theorem pair_inj {x y z w : Pt S} :
    pair x y = pair z w ↔ x = z ∧ y = w := pair_eq_iff

@[simp] theorem fst_zero : (0 : Pt S).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : Pt S).snd = 0 := rfl

@[simp] theorem pair_zero : pair 0 0 = (0 : Pt S) := pair_eta 0

@[simp] theorem fst_add (x y : Pt S) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : Pt S) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_neg (x : Pt S) : (-x).fst = -x.fst := rfl
@[simp] theorem snd_neg (x : Pt S) : (-x).snd = -x.snd := rfl
@[simp] theorem fst_sub (x y : Pt S) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem snd_sub (x y : Pt S) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem pair_add_pair (x y z w : Pt S) :
    pair x y + pair z w = pair (x + z) (y + w) := pair_ext rfl rfl

@[simp] theorem neg_pair (x y : Pt S) : -pair x y = pair (-x) (-y) := pair_ext rfl rfl

@[simp] theorem pair_sub_pair (x y z w : Pt S) :
    pair x y - pair z w = pair (x - z) (y - w) := pair_ext rfl rfl

@[elab_as_elim] theorem pair_induction {P : Pt S → Prop}
    (h : ∀ x y, P (pair x y)) (z) : P z :=
  pair_eta z ▸ h _ _

theorem forall_pair {P : Pt S → Prop} : (∀ z, P z) ↔ ∀ x y, P (pair x y) :=
  ⟨fun h _ _ => h _, fun h z => pair_induction h z⟩

theorem exists_pair {P : Pt S → Prop} : (∃ z, P z) ↔ ∃ x y, P (pair x y) := by
  constructor
  · rintro ⟨z, hz⟩
    cases z using pair_induction
    exact ⟨_, _, hz⟩
  · rintro ⟨_, _, h⟩; exact ⟨_, h⟩

/-- Uses only the given set of coordinates. -/
def In (x : Pt S) (s : Set Key) : Prop := ∀ k ∉ s, x k = 0

theorem In.mono {x : Pt S} {s t : Set Key} (h : x.In s) (hst : s ⊆ t) : x.In t :=
  fun k hk => h k (fun hs => hk (hst hs))

end Pt

namespace Frame

variable {S : PP Mat} {a b : Mat}

open scoped Classical

/-- Read coordinates of a point in the frame. -/
def read (e : Frame a) (x : Pt S) : S.model.El a :=
  S.model.matVec.symm (fun i => x (e i))

@[simp] theorem matVec_read (e : Frame a) (x : Pt S) (i : Idx a) :
    S.model.matVec (e.read x) i = x (e i) := by rw [read, AddEquiv.apply_symm_apply]

/-- Pack into coordinates of a frame. -/
def pack (e : Frame a) (x : S.model.El a) : Pt S :=
  fun k => ∑ i, if e i = k then S.model.matVec x i else 0

theorem pack_apply (e : Frame a) (x : S.model.El a) (k : Key) :
    e.pack x k = ∑ i, if e i = k then S.model.matVec x i else 0 := rfl

theorem pack_in (e : Frame a) (x : S.model.El a) :
    (e.pack x).In e.range := by
  intro k hk
  rw [pack_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hk ⟨i, h⟩

@[simp] theorem pack_coord (e : Frame a) (x : S.model.El a) (i : Idx a) :
    e.pack x (e i) = S.model.matVec x i := by
  simp [pack_apply, e.injective.eq_iff]

@[simp] theorem read_pack (e : Frame a) (x : S.model.El a) :
    e.read (e.pack x) = x := by
  apply S.model.matVec.injective
  funext i; rw [matVec_read, pack_coord]

theorem pack_injective (e : Frame a) : Function.Injective (e.pack (S := S)) :=
  Function.LeftInverse.injective (e.read_pack)

@[simp] theorem pack_inj {e : Frame a} {x y : S.model.El a} :
    e.pack x = e.pack y ↔ x = y := e.pack_injective.eq_iff

theorem pack_read {e : Frame a} {x : Pt S} (h : x.In e.range) :
    e.pack (e.read x) = x := by
  apply Pt.ext; intro k
  by_cases hk : k ∈ e.range
  · obtain ⟨i, rfl⟩ := hk
    rw [pack_coord, matVec_read]
  rw [e.pack_in _ k hk, h k hk]

@[simp] theorem pack_zero (e : Frame a) : e.pack 0 = (0 : Pt S) := by
  apply Pt.ext; intro k; simp [pack_apply]

@[simp] theorem pack_eq_zero {e : Frame a} {x : S.model.El a} :
    e.pack x = 0 ↔ x = 0 := by rw [← e.pack_zero, pack_inj]

@[simp] theorem pack_add (e : Frame a) (x y : S.model.El a) :
    e.pack (x + y) = e.pack x + e.pack y := by
  apply Pt.ext; intro k
  simp only [Pt.add_apply, pack_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  split <;> simp

@[simp] theorem pack_neg (e : Frame a) (x : S.model.El a) :
    e.pack (-x) = -e.pack x := by
  apply add_left_cancel (a := e.pack x)
  rw [← pack_add, add_neg_cancel, add_neg_cancel, pack_zero]

@[simp] theorem pack_sub (e : Frame a) (x y : S.model.El a) :
    e.pack (x - y) = e.pack x - e.pack y := by simp [sub_eq_add_neg]

open Key

@[simp] theorem fst_pack (e : Frame a) (f : Frame b) (x : S.model.El (bip a b)) :
    ((e.pair f).pack x).fst = e.pack (S.model.act bip.fst x) := by
  apply Pt.ext; intro k
  change (e.pair f).pack x (pushBit 0 k) = _
  by_cases hk : k ∈ e.range
  · obtain ⟨i, rfl⟩ := hk
    rw [← pair_left (f := f), pack_coord, pack_coord, S.model.matVec_fst]
  rw [(e.pair f).pack_in _ _ (left_mem_pair.not.mpr hk), e.pack_in _ _ hk]

@[simp] theorem snd_pack (e : Frame a) (f : Frame b) (x : S.model.El (bip a b)) :
    ((e.pair f).pack x).snd = f.pack (S.model.act bip.snd x) := by
  apply Pt.ext; intro k
  change (e.pair f).pack x (pushBit 1 k) = _
  by_cases hk : k ∈ f.range
  · obtain ⟨i, rfl⟩ := hk
    rw [← pair_right (e := e), pack_coord, pack_coord, S.model.matVec_snd]
  rw [(e.pair f).pack_in _ _ (right_mem_pair.not.mpr hk), f.pack_in _ _ hk]

@[simp] theorem pack_pair (e : Frame a) (f : Frame b) (x : S.model.El a) (y : S.model.El b) :
    (e.pair f).pack (S.model.pair x y) = Pt.pair (e.pack x) (f.pack y) := by
  apply Pt.pair_ext
  · rw [fst_pack, S.model.fst_pair, Pt.fst_pair]
  · rw [snd_pack, S.model.snd_pair, Pt.snd_pair]

/-- Change frame, using zero for coordinates not previously present. -/
def change (e : Frame a) (f : Frame b) : Mor a b :=
  Mat.of fun j i => if e i = f j then 1 else 0

theorem act_change (e : Frame a) (f : Frame b) (x : S.model.El a) :
    S.model.act (e.change f) x = f.read (e.pack x) := by
  apply S.model.matVec.injective
  funext j
  rw [S.model.matVec_act, matVec_read, pack_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [change, Mat.get_of]
  split <;> simp

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
