module

public import OAI.GeometricTopology.BallPair.Basic

namespace OAI

@[expose] public section

/-! Finite collections of cubical cells represented by bits. Union, intersection and products preserve the representation. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.CubicalShelling

/-- Least significant coordinates on left; trits. -/
class CubicalPartition (X : Type) where
  size : ℕ
  carrier : Set X
  pos : X → ℕ
  legal (x) : pos x<size

variable {X Y : Type} [CubicalPartition X] [CubicalPartition Y]
open CubicalPartition

instance : CubicalPartition ℝ where
 size := 3
 carrier := Icc (-1) 1
 pos x := if x = -1 then 0 else if x = 1 then 2 else 1
 legal _ := by split; simp; split<;>simp

instance : CubicalPartition (X×Y) where
 size := size X * size Y
 carrier := carrier ×ˢ carrier
 pos x := pos x.1 + size X * pos x.2
 legal x := by
   apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (CubicalPartition.legal x.2))
   rw [Nat.mul_succ]
   linarith [CubicalPartition.legal x.1]

structure EncodedSet (X : Type) [CubicalPartition X] where
  s : Set X
  bits : ℕ
  mem_iff : ∀ x, x ∈ s ↔ x ∈ carrier ∧ bits.testBit (pos x)

def productBits (r u a : ℕ) : ℕ → ℕ → ℕ
| 0, _ => 0
| n+1, b => ((if b.testBit 0 then a%u else 0) ||| (productBits r u a n (b >>> 1)) <<< r)

lemma testBit_productBits {i j r n a b : ℕ} (m : i<r) (h : j<n) :
 (productBits r (2^r) a n b).testBit (i + r*j) = (a.testBit i && b.testBit j) := by
 induction n generalizing j b with
 | zero => omega
 | succ n IH =>
   rw [productBits, Nat.testBit_or, Nat.testBit_shiftLeft]
   cases j with
   | zero =>
     cases e : b.testBit 0 <;> simp [Nat.testBit_mod_two_pow, m, m.not_ge]
   | succ j =>
     have q : r ≤ i+r*j.succ := by rw [Nat.mul_succ]; omega
     have c : i + r*j.succ - r = i+r*j := by rw [Nat.mul_succ]; omega
     rw[c, IH (Nat.lt_of_succ_lt_succ h), Nat.testBit_shiftRight, add_comm 1]
     split_ifs
     · rw [Nat.testBit_mod_two_pow]
       simp [q, q.not_gt]
     simp [q]

namespace EncodedSet

def prod (p : EncodedSet X) (q : EncodedSet Y) : EncodedSet (X×Y) where
 s := p.s ×ˢ q.s
 bits := productBits (size X) (2^size X) p.bits (size Y) q.bits
 mem_iff x := by
    change _ ↔ x ∈ carrier ×ˢ carrier ∧ (productBits ..).testBit (pos x.1+size X*pos x.2)
    rw [testBit_productBits (legal _) (legal _), mem_prod, p.mem_iff, q.mem_iff, mem_prod, Bool.and_eq_true]
    tauto

def union (p q : EncodedSet X) : EncodedSet X where
 s := p.s ∪ q.s
 bits := p.bits|||q.bits
 mem_iff x := by rw [mem_union, p.mem_iff, q.mem_iff, Nat.testBit_or, Bool.or_eq_true, and_or_left]
def inter (p q : EncodedSet X) : EncodedSet X where
 s := p.s ∩ q.s
 bits := p.bits&&&q.bits
 mem_iff x := by rw [mem_inter_iff, p.mem_iff, q.mem_iff, Nat.testBit_and, Bool.and_eq_true]; tauto

def diff (p q : EncodedSet X) : EncodedSet X where
 s := p.s\q.s
 bits := p.bits ^^^ (p.bits&&&q.bits)
 mem_iff x := by
   rw[Set.mem_sdiff, p.mem_iff, q.mem_iff, Nat.testBit_xor, Nat.testBit_and]
   cases p.bits.testBit (pos x) <;> cases q.bits.testBit (pos x) <;> simp

instance : Union (EncodedSet X) := ⟨union⟩
instance : Inter (EncodedSet X) := ⟨inter⟩
instance : SDiff (EncodedSet X) := ⟨diff⟩

def empty (X) [CubicalPartition X] : EncodedSet X := ⟨∅, 0, by simp⟩

lemma eq (p q : EncodedSet X) (h : p.bits = q.bits) :
    p.s = q.s := by ext; rw [p.mem_iff, q.mem_iff, h]
lemma sub (p q : EncodedSet X) (h : p.bits &&& q.bits = p.bits) : p.s ⊆ q.s :=
   Set.inter_eq_left.mp ((p.inter q).eq p h)

end EncodedSet

scoped infixl:76 " ×ⁿ " => EncodedSet.prod
-- + set dot projection EncodedSet.s

/-- trits. bottom, top, rail. -/
def negativeEnd : EncodedSet ℝ := ⟨{-1}, 1, by
 intro x
 change x =-1 ↔ x ∈ Icc (-1) 1 ∧ Nat.testBit 1 (if x = -1 then 0 else if x = 1 then 2 else 1) = true
 split_ifs
 · rename_i h; rw[h]; norm_num
 · exact iff_of_false (by assumption) (fun h => absurd h.2 (by decide))
 · exact iff_of_false (by assumption) (fun h => absurd h.2 (by decide))⟩
def positiveEnd : EncodedSet ℝ := ⟨{1}, 4, by
 intro x
 change x = 1 ↔ x ∈ Icc (-1) 1 ∧ Nat.testBit 4 (if x = -1 then 0 else if x = 1 then 2 else 1) = true
 split_ifs
 · rename_i h; rw[h]; norm_num
 · rename_i h; rw[h]; norm_num; rfl
 · exact iff_of_false (by assumption) (fun h => absurd h.2 (by decide))⟩

def unitSegment : EncodedSet ℝ := ⟨Icc (-1) 1, 7, by
 intro x
 change x ∈ Icc (-1) 1 ↔ x ∈ Icc (-1) 1 ∧ Nat.testBit 7 (if x = -1 then 0 else if x = 1 then 2 else 1) = true
 exact (and_iff_left (by split_ifs<;>decide : Nat.testBit 7 _ = true)).symm⟩

end GeometricTopology.CubicalShelling

end

end

end OAI
