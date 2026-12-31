module

public import OAI.NumberTheory.Langlands.BZCuspidality
public import OAI.NumberTheory.Langlands.BZTwist
public import Mathlib.Data.Multiset.Bind

/-!
# Cuspidals, letters, segments

A letter amounts to a positive-rank cuspidal class; we build in the
decomposition as a unitary one and a real twist. Thus its exponent
is the real twist parameter. A segment of height h is the descending
string of h+1 consecutive letters centered at the specified letter
(so this letter need not itself occur, due to half-integer shifts).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

/-- Unitary positive-rank cuspidal. -/
structure UPCusp (K : Type) [NontriviallyNormedField K] extends Irr K where
  pos : 0 < rank
  cuspidal : Cuspidal toIrr.rep
  unitary : toIrr.rep.Unitarizable

/-- Letter, i.e., cuspidal datum. -/
@[ext]
structure Letter (K : Type) [NontriviallyNormedField K] where
  base : UPCusp K
  exp : ℝ

/-- Segment; `toLetter` is the center of the segment. -/
structure Seg (K : Type) [NontriviallyNormedField K] where
  toLetter : Letter K
  ht : ℕ

namespace UPCusp

@[ext]
lemma ext {x y : UPCusp K} (h : x.toIrr = y.toIrr) : x = y := by
  cases x; cases y; cases h; rfl

section

variable (x : UPCusp K)

/-- Letter of exponent 0. -/
@[instance_reducible]
def toLetter : Letter K := ⟨x, 0⟩

@[simp] lemma base_toLetter : x.toLetter.base = x := rfl
@[simp] lemma exp_toLetter : x.toLetter.exp = 0 := rfl

section Update

variable (v : SmRep.Irr (MGL x.rank K))

open scoped Classical in
@[no_expose]
def updateVal :
    {w : SmRep.Irr (MGL x.rank K) // Cuspidal w.out ∧ w.out.Unitarizable} :=
  if h : Cuspidal v.out ∧ v.out.Unitarizable then ⟨v, h⟩
  else ⟨x.val, x.cuspidal, x.unitary⟩

/-- Replace the irrep by another if valid. -/
@[instance_reducible]
def update : UPCusp K where
  toIrr := ⟨x.rank, (x.updateVal v).val⟩
  pos := x.pos
  cuspidal := (x.updateVal v).property.1
  unitary := (x.updateVal v).property.2

lemma toIrr_update (hc : Cuspidal v.out) (hu : v.out.Unitarizable) :
    (x.update v).toIrr = ⟨x.rank, v⟩ := by
  change Irr.mk _ (x.updateVal v).val = _
  rw [updateVal, dite_eq_left (And.intro hc hu)]

end Update

/-- Smooth dual UPCusp. -/
@[instance_reducible]
def dual : UPCusp K := x.update x.toIrr.dual.val

@[simp] lemma rank_dual : x.dual.rank = x.rank := rfl

end

variable [LocalFld K] [IsUltrametricDist K] (x : UPCusp K)

/-- Twist by a unitary character. Not intended for nonunitary inputs:
falls back to the original UPCusp if the twist is invalid. -/
@[instance_reducible]
def twist (χ : LocalChar K) : UPCusp K := x.update (x.toIrr.twist χ).val

@[simp] lemma rank_twist (χ : LocalChar K) : (x.twist χ).rank = x.rank := rfl

end UPCusp

namespace Letter

section

variable (x : Letter K)

/-- Segment of height zero. -/
@[instance_reducible]
def toSeg : Seg K := ⟨x, 0⟩

@[simp] lemma toLetter_toSeg : x.toSeg.toLetter = x := rfl
@[simp] lemma ht_toSeg : x.toSeg.ht = 0 := rfl

/-- Rank of the underlying irrep. -/
@[instance_reducible]
def rank : ℕ := x.base.rank

lemma pos : 0 < x.rank := x.base.pos

/-- Shift the exponent. -/
@[instance_reducible]
def shift (a : ℝ) : Letter K := ⟨x.base, x.exp + a⟩

@[simp] lemma base_shift (a : ℝ) : (x.shift a).base = x.base := rfl
@[simp] lemma exp_shift (a : ℝ) : (x.shift a).exp = x.exp + a := rfl
@[simp] lemma rank_shift (a : ℝ) : (x.shift a).rank = x.rank := rfl

/-- Smooth dual on letters. -/
@[instance_reducible]
def dual : Letter K := ⟨x.base.dual, -x.exp⟩

@[simp] lemma base_dual : x.dual.base = x.base.dual := rfl
@[simp] lemma exp_dual : x.dual.exp = -x.exp := rfl
@[simp] lemma rank_dual : x.dual.rank = x.rank := rfl

end

variable [LocalFld K] [IsUltrametricDist K] (x : Letter K)

/-- Irrep of the letter. -/
@[instance_reducible]
def toIrr : Irr K := x.base.toIrr.nu x.exp

@[simp] lemma rank_toIrr : x.toIrr.rank = x.rank := rfl

variable (χ : LocalChar K)

/-- Character twist on letters. -/
@[instance_reducible]
def twist : Letter K :=
  ⟨x.base.twist χ.unitaryPart, x.exp + χ.exponent⟩

@[simp] lemma base_twist : (x.twist χ).base = x.base.twist χ.unitaryPart := rfl
@[simp] lemma exp_twist : (x.twist χ).exp = x.exp + χ.exponent := rfl
@[simp] lemma rank_twist : (x.twist χ).rank = x.rank := rfl

end Letter

@[simp] lemma UPCusp.rank_toLetter (x : UPCusp K) : x.toLetter.rank = x.rank := rfl

namespace Seg

@[ext]
lemma ext {s t : Seg K} (h : s.toLetter = t.toLetter) (h' : s.ht = t.ht) : s = t := by
  cases s; cases t; cases h; cases h'; rfl

section

variable (s : Seg K)

/-- Center base. -/
@[instance_reducible]
def base : UPCusp K := s.toLetter.base

/-- Center exponent. -/
def exp : ℝ := s.toLetter.exp

@[simp] lemma base_toLetter : s.toLetter.base = s.base := rfl
@[simp] lemma exp_toLetter : s.toLetter.exp = s.exp := rfl
@[simp] lemma rank_toLetter : s.toLetter.rank = s.base.rank := rfl

/-- Total rank. -/
@[instance_reducible]
def rank : ℕ := (s.ht + 1) * s.base.rank

lemma pos : 0 < s.rank := Nat.mul_pos (Nat.succ_pos _) s.base.pos

/-- The letter in position i (descending order, starting at 0). -/
@[instance_reducible]
def letter (i : ℕ) : Letter K :=
  s.toLetter.shift (s.ht / 2 - i : ℝ)

@[simp] lemma base_letter (i : ℕ) : (s.letter i).base = s.base := rfl
@[simp] lemma exp_letter (i : ℕ) : (s.letter i).exp = s.exp + (s.ht / 2 - i : ℝ) := rfl
@[simp] lemma rank_letter (i : ℕ) : (s.letter i).rank = s.base.rank := rfl

/-- The string of letters of the segment, in descending order. -/
def letters : List (Letter K) := (List.range (s.ht + 1)).map s.letter

@[simp] lemma length_letters : s.letters.length = s.ht + 1 := by simp [letters]

lemma mem_letters {x : Letter K} : x ∈ s.letters ↔ ∃ i ≤ s.ht, s.letter i = x := by
  simp only [letters, List.mem_map, List.mem_range, Nat.lt_succ_iff]

/-- Two segments are unlinked if one contains the other, or they are
disjoint and nonadjacent. In particular repetitions are unlinked. -/
def Unlinked (t : Seg K) : Prop :=
  s.letters ⊆ t.letters ∨ t.letters ⊆ s.letters ∨
  (∀ x ∈ s.letters, ∀ y ∈ t.letters, x ≠ y ∧ x.shift 1 ≠ y ∧ y.shift 1 ≠ x)

/-- Shift center exponent. -/
@[instance_reducible]
def shift (a : ℝ) : Seg K := ⟨s.toLetter.shift a, s.ht⟩

@[simp] lemma base_shift (a : ℝ) : (s.shift a).base = s.base := rfl
@[simp] lemma exp_shift (a : ℝ) : (s.shift a).exp = s.exp + a := rfl
@[simp] lemma toLetter_shift (a : ℝ) : (s.shift a).toLetter = s.toLetter.shift a := rfl
@[simp] lemma ht_shift (a : ℝ) : (s.shift a).ht = s.ht := rfl
@[simp] lemma rank_shift (a : ℝ) : (s.shift a).rank = s.rank := rfl

/-- Smooth dual on segments. -/
@[instance_reducible]
def dual : Seg K := ⟨s.toLetter.dual, s.ht⟩

@[simp] lemma base_dual : s.dual.base = s.base.dual := rfl
@[simp] lemma exp_dual : s.dual.exp = -s.exp := rfl
@[simp] lemma toLetter_dual : s.dual.toLetter = s.toLetter.dual := rfl
@[simp] lemma ht_dual : s.dual.ht = s.ht := rfl
@[simp] lemma rank_dual : s.dual.rank = s.rank := rfl

end

variable [LocalFld K] [IsUltrametricDist K] (s : Seg K) (χ : LocalChar K)

/-- Character twist on segments. -/
@[instance_reducible]
def twist : Seg K := ⟨s.toLetter.twist χ, s.ht⟩

@[simp] lemma base_twist : (s.twist χ).base = s.base.twist χ.unitaryPart := rfl
@[simp] lemma exp_twist : (s.twist χ).exp = s.exp + χ.exponent := rfl
@[simp] lemma toLetter_twist : (s.twist χ).toLetter = s.toLetter.twist χ := rfl
@[simp] lemma ht_twist : (s.twist χ).ht = s.ht := rfl
@[simp] lemma rank_twist : (s.twist χ).rank = s.rank := rfl

end Seg

@[simp] lemma Letter.base_toSeg (x : Letter K) : x.toSeg.base = x.base := rfl
@[simp] lemma Letter.exp_toSeg (x : Letter K) : x.toSeg.exp = x.exp := rfl

@[simp] lemma Letter.rank_toSeg (x : Letter K) : x.toSeg.rank = x.rank := by
  simp [Seg.rank, Letter.rank]

/-- Expand a multisegment into a multiset of letters. -/
def expand (m : Multiset (Seg K)) : Multiset (Letter K) :=
  m.bind fun s => ↑s.letters

/-- All segments pairwise unlinked. -/
def PairwiseUnlinked (m : Multiset (Seg K)) : Prop :=
  ∀ s ∈ m, ∀ t ∈ m, s.Unlinked t

end OAI.NumberTheory.Langlands.BZ
