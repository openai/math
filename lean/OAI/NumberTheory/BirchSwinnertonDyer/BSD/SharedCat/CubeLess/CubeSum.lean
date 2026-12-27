module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Prod
public import Mathlib.Data.Finset.Sum

/-!
# Reindexing and multiplying (dual) cubes

The signs for reindexing count inversions on the subset.
-/

@[expose] public section

noncomputable section



universe w w' v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

namespace CubeLess

open OrderDual

variable {I J K : Type*} [LinearOrder I] [LinearOrder J] [LinearOrder K]

theorem step {s t : Finset I} (hle : s ⊆ t) (h : s.card + 1 = t.card) :
    ∃ i, i ∉ s ∧ insert i s = t := by
  have hlt : s ⊂ t := lt_of_le_of_ne hle (by rintro rfl; omega)
  obtain ⟨i,hi,hni⟩ := Finset.exists_of_ssubset hlt
  refine ⟨i,hni,Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hi hle) ?_⟩
  rw [Finset.card_insert_of_notMem hni,h]

def orient (s : Finset I) (i : I) : ℤˣ :=
  ∏ j ∈ s, if j < i then -1 else 1

lemma inc_insert {s : Finset I} {i} (h : i ∉ s) :
    (cubeLess I).inc s (insert i s) = orient s i := by
  rw [cubeLess_inc_insert h,orient, ← Finset.prod_filter,Finset.prod_const]
  simp

def perm {A B : Type*} (e : A ≃ B) : Finset A ≃o Finset B where
  toEquiv := e.finsetCongr
  map_rel_iff' := Finset.map_subset_map

lemma perm_apply {A B : Type*} (e : A ≃ B) (s) : perm e s = s.map e.toEmbedding := rfl

section perm
variable (e : I ≃ J)

def factor (i j : I) : ℤˣ := if i < j ∧ e j < e i then -1 else 1

/-- Sign by inversions. -/
def sign (s : Finset I) : ℤˣ :=
  ∏ i ∈ s, ∏ j ∈ s, factor e i j

@[simp] lemma sign_empty : sign e ∅ = 1 := by simp [sign]

lemma pair_factor (i j) : factor e i j * factor e j i =
    (if j < i then -1 else 1) * if e j < e i then -1 else 1 := by
  obtain rfl | h := eq_or_ne i j
  · simp [factor]
  rcases lt_or_gt_of_ne h with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (e.injective.ne h) with h₂|h₂ <;>
    simp [factor,h₁,h₂,not_lt_of_ge h₁.le,not_lt_of_ge h₂.le]

lemma sign_insert {s} {i} (h : i ∉ s) :
    sign e (insert i s) = orient s i * orient (perm e s) (e i) * sign e s := by
  simp only [sign, Finset.prod_insert h, Finset.prod_mul_distrib]
  rw [show factor e i i = 1 by simp [factor], one_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [pair_factor, Finset.prod_mul_distrib, orient, perm_apply, Finset.prod_map]
  rfl

lemma perm_inc (s t : Finset I) :
    (cubeLess I).inc s t * (sign e s : ℤ) =
    sign e t * (cubeLess J).inc (perm e s) (perm e t) := by
  by_cases h : ∃ i, i ∉ s ∧ insert i s = t
  · obtain ⟨i,hi,rfl⟩ := h
    have hp : perm e (insert i s) = insert (e i) (perm e s) := by simp [perm_apply]
    rw [hp, inc_insert hi, inc_insert (by simp [perm_apply,hi]), sign_insert e hi]
    simp only [← Units.val_mul]
    rw [mul_right_comm, mul_assoc (orient s i) (orient (perm e s) _), Int.units_mul_self,mul_one]
  · have z : (cubeLess I).inc s t = 0 := not_ne_iff.mp fun a => h ((cubeLess_inc_ne_zero ..).mp a)
    have z' : (cubeLess J).inc (perm e s) (perm e t) = 0 := by
      by_contra a
      refine h (step ((perm e).le_iff_le.mp ((cubeLess J).le a)) ?_)
      have := (cubeLess J).step a
      simp only [perm_apply,cubeLess_deg,Finset.card_map] at this
      omega
    rw [z,z',mul_zero,zero_mul]

lemma sign_mono (h : StrictMono e) (s) : sign e s = 1 := by
  apply Finset.prod_eq_one; intro i _
  apply Finset.prod_eq_one; intro j _
  exact _root_.ite_eq_right (fun k => not_lt_of_ge (h k.1).le k.2)

end perm

structure Blocks (I J K : Type*) [LinearOrder I] [LinearOrder J] [LinearOrder K] where
  e : I ⊕ J ≃ K
  inl : StrictMono (fun i => e (.inl i))
  inr : StrictMono (fun j => e (.inr j))
  cross : ∀ i j, e (.inl i) < e (.inr j)

namespace Blocks

variable (b : Blocks I J K)

def combine : Finset I × Finset J ≃o Finset K :=
  Finset.sumEquiv.symm.trans (perm b.e)

lemma combine_apply (s t) :
    b.combine (s,t) = (s.disjSum t).map b.e.toEmbedding := rfl

lemma empty : b.combine (∅,∅) = ∅ := by simp [combine_apply]

lemma card (s t) : (b.combine (s,t)).card = s.card + t.card := by simp [combine_apply]

lemma insert_inl (s t i) :
    b.combine (insert i s,t) = insert (b.e (.inl i)) (b.combine (s,t)) := by
  have h : (insert i s).disjSum t = insert (.inl i) (s.disjSum t) := by
    ext (x|x) <;> simp
  simp [combine_apply,h]

lemma insert_inr (s t j) :
    b.combine (s,insert j t) = insert (b.e (.inr j)) (b.combine (s,t)) := by
  have h : s.disjSum (insert j t) = insert (.inr j) (s.disjSum t) := by
    ext (x|x) <;> simp
  simp [combine_apply,h]

lemma orient_inl (s t i) :
    orient (b.combine (s,t)) (b.e (.inl i)) = orient s i := by
  have hl : ∀ x, b.e (.inl x) < b.e (.inl i) ↔ x < i := fun _ => b.inl.lt_iff_lt
  have hr : ∀ y, ¬ b.e (.inr y) < b.e (.inl i) := fun _ => not_lt_of_ge (b.cross ..).le
  simp [combine_apply,orient,Finset.prod_disjSum,hl,hr]

lemma orient_inr (s t j) :
    orient (b.combine (s,t)) (b.e (.inr j)) =
      Int.negOnePow (-s.card) * orient t j := by
  have hr : ∀ y, b.e (.inr y) < b.e (.inr j) ↔ y < j := fun _ => b.inr.lt_iff_lt
  simp [combine_apply,orient,Finset.prod_disjSum,b.cross,hr]
  ext; simp [Int.coe_negOnePow_natCast]

def dual :
    CellProd (Finset I)ᵒᵈ (Finset J)ᵒᵈ ≃o (Finset K)ᵒᵈ :=
  let e : CellProd (Finset I)ᵒᵈ (Finset J)ᵒᵈ ≃o (Finset I × Finset J)ᵒᵈ :=
    { toFun := fun x => toDual (ofDual x.fst, ofDual x.snd)
      invFun := fun y => ⟨toDual (ofDual y).1, toDual (ofDual y).2⟩
      map_rel_iff' := Iff.rfl }
  e.trans b.combine.dual

lemma dual_apply (s t) : b.dual ⟨toDual s,toDual t⟩ = toDual (b.combine (s,t)) := rfl

variable [Finite (Finset I)] [Finite (Finset J)] [Finite (Finset K)]

lemma deg (x) :
    ((cubeLess I).dual.prod (cubeLess J).dual).deg x =
    (cubeLess K).dual.deg (b.dual x) := by
  obtain ⟨s,t⟩ := x
  simp [show ofDual (b.dual ⟨s,t⟩) = b.combine (ofDual s,ofDual t) from rfl,card]
  omega

lemma inc (x y) :
    ((cubeLess I).dual.prod (cubeLess J).dual).inc x y =
    (cubeLess K).dual.inc (b.dual x) (b.dual y) := by
  by_cases h : ∃ k, k ∉ ofDual (b.dual y) ∧ insert k (ofDual (b.dual y)) = ofDual (b.dual x)
  · obtain ⟨k,hk,he⟩ := h
    obtain ⟨s,t,rfl⟩ : ∃ s t, y = ⟨toDual s,toDual t⟩ := ⟨_,_,rfl⟩
    rw [Cell.dual_inc, ← he, inc_insert hk]
    change _ ∉ b.combine (s,t) at hk
    change insert k (b.combine (s,t)) = _ at he
    change _ = (orient (b.combine (s,t)) k : ℤ)
    obtain ⟨i|j,rfl⟩ := b.e.surjective k
    · have hi : i ∉ s := by simpa [combine_apply] using hk
      rw [← insert_inl] at he
      have ex : x = ⟨toDual (insert i s),toDual t⟩ := b.dual.injective he.symm
      rw [ex,Cell.prod_inc_horiz,orient_inl]
      exact inc_insert hi
    · have hj : j ∉ t := by simpa [combine_apply] using hk
      rw [← insert_inr] at he
      have ex : x = ⟨toDual s,toDual (insert j t)⟩ := b.dual.injective he.symm
      rw [ex,Cell.prod_inc_vert,orient_inr,Units.val_mul]
      exact congrArg (_ * ·) (inc_insert hj)
  · have z : (cubeLess K).dual.inc (b.dual x) (b.dual y) = 0 :=
      not_ne_iff.mp fun a => h ((cubeLess_inc_ne_zero ..).mp a)
    rw [z]
    by_contra a
    refine h (step (b.dual.monotone (((cubeLess I).dual.prod (cubeLess J).dual).le a)) ?_)
    have := ((cubeLess I).dual.prod (cubeLess J).dual).step a
    simp only [b.deg, Cell.dual_deg, cubeLess_deg] at this
    omega

end Blocks
end CubeLess
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
