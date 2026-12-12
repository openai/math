import OAI.Topology.Cell.Attachment

/-!
Finite bit masks represent cubical subsets. Equality and inclusion of the masks certify the set
identities used when gluing cells along faces.
-/

namespace OAI.Geometry.DiskEmbedding.CubicalCertificate

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

class BitPartition(X : Type) where
  size : ℕ
  carrier : Set X
  index : X→ℕ
  index_lt(x) : index x < size

variable {X Y : Type} [BitPartition X] [BitPartition Y]
open BitPartition

instance : BitPartition ℝ where
 size := 3
 carrier := Icc (-1) 1
 index x := if x = -1 then 0 else if x = 1 then 2 else 1
 index_lt _:=by split; simp; split<;>simp

instance : BitPartition (X×Y) where
 size := size X * size Y
 carrier := carrier ×ˢ carrier
 index x := index x.1 + size X * index x.2
 index_lt x := by
   apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (BitPartition.index_lt x.2))
   rw [Nat.mul_succ]
   linarith [BitPartition.index_lt x.1]

structure EncodedSet (X : Type) [BitPartition X] where
  carrier : Set X
  bits : ℕ
  mem_iff : ∀x, x ∈ carrier ↔ x ∈ BitPartition.carrier ∧ bits.testBit (index x)

def prodBits (r u a : ℕ) : ℕ→ℕ→ℕ
| 0, _ => 0
| n+1, b => ((if b.testBit 0 then a%u else 0) ||| (prodBits r u a n (b >>> 1)) <<< r)

lemma testBit_prodBits {i j r n a b : ℕ} (m : i < r) (h : j < n) :
 (prodBits r (2^r) a n b).testBit (i + r*j) = (a.testBit i && b.testBit j) := by
 induction n generalizing j b with
 | zero=>omega
 | succ n IH=>
   rw [prodBits, Nat.testBit_or, Nat.testBit_shiftLeft]
   cases j with
   | zero=>
     cases e : b.testBit 0 <;> simp [Nat.testBit_mod_two_pow, m, m.not_ge]
   | succ j=>
     have q:r≤ i+r*j.succ:=by rw [Nat.mul_succ]; omega
     have c:i + r*j.succ - r = i+r*j:=by rw [Nat.mul_succ]; omega
     rw[c, IH (Nat.lt_of_succ_lt_succ h), Nat.testBit_shiftRight, add_comm 1]
     split_ifs
     · rw [Nat.testBit_mod_two_pow]
       simp [q, q.not_gt]
     simp [q]

namespace EncodedSet

def prod (p : EncodedSet X) (q : EncodedSet Y) : EncodedSet (X×Y) where
 carrier := p.carrier×ˢq.carrier
 bits := prodBits (size X) (2^size X) p.bits (size Y) q.bits
 mem_iff x := by
    change _ ↔ x ∈ BitPartition.carrier ×ˢ BitPartition.carrier ∧ (prodBits ..).testBit (index x.1+size X*index x.2)
    rw [testBit_prodBits (index_lt _) (index_lt _), mem_prod, p.mem_iff, q.mem_iff, mem_prod,
        Bool.and_eq_true]
    tauto

def union (p q : EncodedSet X) : EncodedSet X where
 carrier := p.carrier∪q.carrier
 bits:= p.bits|||q.bits
 mem_iff x:=by rw [mem_union,p.mem_iff,q.mem_iff,Nat.testBit_or,Bool.or_eq_true,and_or_left]

def inter (p q : EncodedSet X) : EncodedSet X where
 carrier := p.carrier∩q.carrier
 bits := p.bits&&&q.bits
 mem_iff x:=by rw [mem_inter_iff,p.mem_iff,q.mem_iff,Nat.testBit_and,Bool.and_eq_true];tauto

def diff (p q : EncodedSet X) : EncodedSet X where
 carrier := p.carrier\q.carrier
 bits := p.bits ^^^ (p.bits&&&q.bits)
 mem_iff x := by
   rw[Set.mem_sdiff, p.mem_iff, q.mem_iff, Nat.testBit_xor, Nat.testBit_and]
   cases p.bits.testBit (index x) <;> cases q.bits.testBit (index x) <;> simp

instance : Union (EncodedSet X) := ⟨union⟩

instance : Inter (EncodedSet X) := ⟨inter⟩

instance : SDiff (EncodedSet X) := ⟨diff⟩

def empty (X) [BitPartition X] : EncodedSet X := ⟨∅, 0, by simp⟩

lemma eq_of_bits (p q : EncodedSet X) (h : p.bits = q.bits) : p.carrier = q.carrier := by
  ext; rw [p.mem_iff, q.mem_iff, h]

lemma subset_of_bits (p q : EncodedSet X) (h : p.bits &&& q.bits = p.bits) :
    p.carrier ⊆ q.carrier :=
   Set.inter_eq_left.mp ((p.inter q).eq_of_bits p h)

end EncodedSet

scoped infixl:76 " ×ⁿ " => EncodedSet.prod

def negEnd : EncodedSet ℝ := ⟨{-1}, 1, by
 intro x
 change x=-1 ↔ x ∈ Icc (-1) 1 ∧ Nat.testBit 1 (if x = -1 then 0 else if x = 1 then 2 else 1) = true
 split_ifs
 · rename_i h; rw[h]; norm_num
 · exact iff_of_false (by assumption) (fun h => absurd h.2 (by decide))
 · exact iff_of_false (by assumption) (fun h=> absurd h.2 (by decide))⟩

def posEnd : EncodedSet ℝ := ⟨{1}, 4, by
 intro x
 change x = 1 ↔ x ∈ Icc (-1) 1 ∧ Nat.testBit 4 (if x = -1 then 0 else if x = 1 then 2 else 1) = true
 split_ifs
 · rename_i h; rw[h]; norm_num
 · rename_i h; rw[h]; norm_num; rfl
 · exact iff_of_false (by assumption) (fun h=> absurd h.2 (by decide))⟩

def interval : EncodedSet ℝ := ⟨Icc (-1) 1, 7, by
 intro x
 change x ∈ Icc (-1) 1 ↔ x ∈ Icc (-1) 1 ∧ Nat.testBit 7 (if x = -1 then 0 else if x =
     1 then 2 else 1) = true
 exact (and_iff_left (by split_ifs<;>decide :Nat.testBit 7 _=true)).symm⟩

end

end OAI.Geometry.DiskEmbedding.CubicalCertificate

namespace OAI.Geometry.DiskEmbedding.CubicalCertificate

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X Y Z : Type} [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
 [T2Space X][T2Space Y][T2Space Z]
 [BitPartition X][BitPartition Y][BitPartition Z]
 {n m k : ℕ}

structure Cell (X : Type)[TopologicalSpace X][BitPartition X] (d : ℕ) where
   whole : EncodedSet X
   boundary : EncodedSet X
   isCell : Topology.Cell.IsCell d whole.carrier boundary.carrier

structure SplitCell (X : Type)[TopologicalSpace X][BitPartition X] (n : ℕ) where
   whole : EncodedSet X
   face : EncodedSet X
   other : EncodedSet X
   seam : EncodedSet X
   isSplitCell : Topology.Cell.IsSplitCell n whole.carrier face.carrier other.carrier seam.carrier

def Cell.prod (p : Cell X n) (q : Cell Y m) : Cell (X×Y) (n+m) :=
 ⟨p.whole ×ⁿ q.whole, p.boundary ×ⁿ q.whole ∪ p.whole ×ⁿ q.boundary, p.isCell.prod q.isCell⟩

def SplitCell.swap (p : SplitCell X n) : SplitCell X n :=
  ⟨p.whole, p.other, p.face, p.seam, p.isSplitCell.swap⟩

def SplitCell.prod (p : SplitCell X n) (q : Cell Y m) : SplitCell (X×Y) (n+m) :=
 ⟨p.whole ×ⁿ q.whole, p.face ×ⁿ q.whole, p.whole ×ⁿ q.boundary ∪ p.other ×ⁿ q.whole,
     p.face ×ⁿ q.boundary ∪ p.seam ×ⁿ q.whole, p.isSplitCell.prod_left q.isCell⟩

def Cell.prodSplit(p : Cell X n) (q : SplitCell Y m) : SplitCell (X×Y) (n+m) :=
 ⟨p.whole ×ⁿ q.whole, p.whole ×ⁿ q.face, p.boundary ×ⁿ q.whole ∪ p.whole ×ⁿ q.other,
     p.boundary ×ⁿ q.face ∪ p.whole ×ⁿ q.seam, q.isSplitCell.prod_right p.isCell⟩

def prod_faces (p : Cell X n) (q : Cell Y m) (r : SplitCell Z k) : SplitCell ((X×Y)×Z) (n+m+k) :=
 let O := p.whole ×ⁿ q.boundary ×ⁿ r.whole ∪ p.whole ×ⁿ q.whole ×ⁿ r.face
 let N := p.boundary ×ⁿ q.whole ×ⁿ r.whole ∪ p.whole ×ⁿ q.whole ×ⁿ r.other
 ⟨p.whole ×ⁿ q.whole ×ⁿ r.whole, O, N, O∩N, Topology.Cell.IsSplitCell.prod_faces p.isCell q.isCell
     r.isSplitCell⟩

def Cell.attach (p : Cell X (n+1)) (q : SplitCell X n)
    (test : (p.whole∩q.whole).bits = q.face.bits)(face : (q.face∩p.boundary).bits = q.face.bits) :
    Cell X (n+1) := ⟨p.whole∪q.whole, p.boundary \ q.face ∪ q.other,
       p.isCell.attach_face q.isSplitCell ((p.whole∩q.whole).eq_of_bits q.face test) (q.face.subset_of_bits p.boundary face)⟩

omit [T2Space X] in
lemma Cell.certify (p : Cell X n) (u r : EncodedSet X) (e : p.whole.bits = u.bits)
    (g : p.boundary.bits = r.bits) :
    Topology.Cell.IsCell n u.carrier r.carrier := by
 convert! p.isCell using 1
 · exact u.eq_of_bits _ e.symm
 exact r.eq_of_bits _ g.symm

def negCell : Cell ℝ 0 := ⟨negEnd, EncodedSet.empty ℝ, Topology.Cell.IsCell.point (-1)⟩

def posCell : Cell ℝ 0 := ⟨posEnd, EncodedSet.empty ℝ, Topology.Cell.IsCell.point 1⟩

def intervalCell : Cell ℝ 1 := ⟨interval, negEnd∪posEnd, by
   have h := (Topology.EmbeddedArc.uIcc (show (-1 : ℝ) ≠ 1 by norm_num)).isCell
   rw [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] at h
   exact h⟩

def intervalNegFace : SplitCell ℝ 0 :=
  ⟨interval, negEnd, posEnd, EncodedSet.empty ℝ, intervalCell.isCell, negCell.isCell,
      posCell.isCell, by
 ext x; change x= -1 ∧ x=1 ↔ False; exact iff_of_false (by rintro ⟨rfl,h⟩;norm_num at h) id⟩

def intervalPosFace : SplitCell ℝ 0 := intervalNegFace.swap

scoped infixl:68 " ⊠ᵒ " => Cell.prod
scoped infixl:68 " ◁ᵒ " => Cell.prodSplit
scoped infixl:68 " ▷ᵒ " => SplitCell.prod

end

end OAI.Geometry.DiskEmbedding.CubicalCertificate
