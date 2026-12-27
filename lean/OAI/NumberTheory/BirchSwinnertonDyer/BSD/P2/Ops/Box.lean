module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

abbrev Box (d : Type*) := d → NonemptyInterval ℝ

open NonemptyInterval

def seg (a b : ℝ) : NonemptyInterval ℝ :=
  ⟨(a, max b a), le_max_right ..⟩

section Interval
variable {a b c d : ℝ} {s t : NonemptyInterval ℝ}

instance : IsOrderedCancelAddMonoid (NonemptyInterval ℝ) where
  add_le_add_left _ _ h c := ⟨add_le_add_left h.1 c.fst, add_le_add_left h.2 c.snd⟩
  le_of_add_le_add_left _ _ _ h := ⟨le_of_add_le_add_left h.1, le_of_add_le_add_left h.2⟩

lemma length_mono (h : s ≤ t) : s.length ≤ t.length :=
  sub_le_sub h.2 h.1

@[simp] lemma seg_toProd (a b) : (seg a b).toProd = (a,max b a) := rfl

lemma seg_snd (h : a ≤ b) : (seg a b).snd = b :=
  max_eq_left h

@[simp] lemma seg_length (a b) : (seg a b).length = max (b-a) 0 := by
  simp [NonemptyInterval.length, ← max_sub_sub_right]

@[simp] lemma seg_self (a : ℝ) : seg a a = NonemptyInterval.pure a := by
  ext <;> simp

@[simp] lemma seg_fst_snd (s : NonemptyInterval ℝ) : seg s.fst s.snd = s := by
  ext <;> simp [s.fst_le_snd]

lemma seg_le : seg a b ≤ s ↔ (a ∈ s ∧ b ≤ s.snd) := by
  rw [le_def, mem_def]
  simp [and_comm, and_left_comm, and_assoc]

lemma le_seg (h : a ≤ b) : s ≤ seg a b ↔ a ≤ s.fst ∧ s.snd ≤ b := by
  simp [le_def, h]

lemma seg_add_seg (h : a ≤ b) (h' : c ≤ d) : seg a b + seg c d = seg (a+c) (b+d) := by
  ext <;> simp [h, h', add_le_add h h']

end Interval

variable {d : Type*}

def pointBox (x : d → ℝ) : Box d := fun i => NonemptyInterval.pure (x i)

@[simp] lemma pointBox_apply (x : d → ℝ) (i) :
    pointBox x i = NonemptyInterval.pure (x i) := rfl
@[simp] lemma pointBox_zero : pointBox (d:=d) 0 = 0 := rfl

lemma pointBox_le {x : d → ℝ} {B : Box d} : pointBox x ≤ B ↔ ∀ i, x i ∈ B i := Iff.rfl

@[simp] lemma pointBox_add_pointBox (x y : d → ℝ) :
    pointBox x + pointBox y = pointBox (x+y) := rfl

lemma pointBox_neg (x : d → ℝ) : pointBox (-x) = -pointBox x := rfl

namespace Box

def lo (B : Box d) (i : d) : ℝ := (B i).fst
def hi (B : Box d) (i : d) : ℝ := (B i).snd

lemma lo_le_hi (B : Box d) : B.lo ≤ B.hi := fun i => (B i).fst_le_snd

lemma le_iff {A B : Box d} : A ≤ B ↔ B.lo ≤ A.lo ∧ A.hi ≤ B.hi := forall_and

@[simp] lemma lo_add (A B : Box d) : (A+B).lo = A.lo + B.lo := rfl
@[simp] lemma hi_add (A B : Box d) : (A+B).hi = A.hi + B.hi := rfl
@[simp] lemma lo_pointBox (x : d → ℝ) : (pointBox x).lo = x := rfl
@[simp] lemma hi_pointBox (x : d → ℝ) : (pointBox x).hi = x := rfl

open Classical

def put (B : Box d) (i : d) (s : NonemptyInterval ℝ) : Box d :=
  fun j => if j = i then s else B j

def only (i : d) (s : NonemptyInterval ℝ) : Box d := put 0 i s

def mix (D : Finset d) (A B : Box d) : Box d :=
  fun j => if j ∈ D then A j else B j

variable {A B A' B' : Box d} {i j : d} {s t : NonemptyInterval ℝ} {D : Finset d}

@[simp] lemma put_same : A.put i s i = s := _root_.ite_eq_left rfl
@[simp] lemma put_other (h : j ≠ i) : A.put i s j = A j := _root_.ite_eq_right h

@[simp] lemma only_same : only i s i = s := put_same
@[simp] lemma only_other (h : j ≠ i) : only i s j = 0 := put_other h

@[simp] lemma mix_mem (h : i ∈ D) : mix D A B i = A i := _root_.ite_eq_left h
@[simp] lemma mix_notMem (h : i ∉ D) : mix D A B i = B i := _root_.ite_eq_right h

@[simp] lemma put_put : (A.put i s).put i t = A.put i t := by
  funext k; by_cases h : k = i <;> simp [h]

@[simp] lemma put_self : A.put i (A i) = A := by
  funext k; by_cases h : k = i <;> simp [h]

@[simp] lemma only_zero : only i 0 = 0 := put_self (A:=(0 : Box d))

@[simp] lemma mix_self : mix D A A = A := by
  funext i; by_cases h : i ∈ D <;> simp [h]

lemma put_comm (h : i ≠ j) : (A.put i s).put j t = (A.put j t).put i s := by
  funext k; simp [put]; split_ifs <;> simp_all

lemma put_add_put : A.put i s + B.put i t = (A+B).put i (s+t) := by
  funext k; by_cases h : k = i <;> simp [h]

lemma put_add : A.put i s + B = (A+B).put i (s + B i) := by
  funext k; by_cases h : k = i <;> simp [h]

lemma add_put : A + B.put i t = (A+B).put i (A i + t) := by
  funext k; by_cases h : k = i <;> simp [h]

lemma only_add_only : only i s + only i t = only i (s+t) := by
  simp [only, put_add_put]

lemma add_only : A + only i s = A.put i (A i + s) := by
  simp [only, add_put]

lemma mix_add_mix : mix D A B + mix D A' B' = mix D (A+A') (B+B') := by
  funext k; by_cases h : k ∈ D <;> simp [h]

lemma put_mono (h : A ≤ B) (h' : s ≤ t) : A.put i s ≤ B.put i t := by
  intro j; by_cases e : j = i
  · simpa [e]
  · simpa [e] using h j

lemma only_mono (h : s ≤ t) : only i s ≤ only i t := put_mono le_rfl h

lemma mix_mono (h : A ≤ A') (h' : B ≤ B') : mix D A B ≤ mix D A' B' := by
  intro j; by_cases e : j ∈ D
  · simpa [e] using h j
  · simpa [e] using h' j

def volOn (D : Finset d) (B : Box d) : ℝ := ∏ i ∈ D, (B i).length

def vol [Fintype d] (B : Box d) : ℝ := B.volOn Finset.univ

lemma volOn_nonneg (A : Box d) (D) : 0 ≤ A.volOn D :=
  Finset.prod_nonneg fun i _ => (A i).length_nonneg

lemma vol_nonneg [Fintype d] (A : Box d) : 0 ≤ A.vol := A.volOn_nonneg _

lemma volOn_congr (h : ∀ i ∈ D, A i = B i) : A.volOn D = B.volOn D :=
  Finset.prod_congr rfl fun i hi => congrArg NonemptyInterval.length (h i hi)

lemma volOn_mono' (h : ∀ i ∈ D, A i ≤ B i) : A.volOn D ≤ B.volOn D :=
  Finset.prod_le_prod₀ (fun i _ => (A i).length_nonneg) (fun i hi => length_mono (h i hi))

lemma volOn_mono (h : A ≤ B) : A.volOn D ≤ B.volOn D :=
  volOn_mono' fun i _ => h i

lemma vol_mono [Fintype d] (h : A ≤ B) : A.vol ≤ B.vol := volOn_mono h

lemma volOn_eq_zero (hi : i ∈ D) (h : (A i).length = 0) : A.volOn D = 0 :=
  Finset.prod_eq_zero hi h

lemma volOn_pos : 0 < A.volOn D ↔ ∀ i ∈ D, 0 < (A i).length := by
  refine ⟨fun h i hi => lt_of_le_of_ne (A i).length_nonneg ?_, Finset.prod_pos⟩
  exact fun he => h.ne' (volOn_eq_zero hi he.symm)

@[simp] lemma volOn_empty : A.volOn ∅ = 1 := Finset.prod_empty

@[simp] lemma volOn_add_pointBox {x} : (A + pointBox x).volOn D = A.volOn D := by
  simp [volOn]

@[simp] lemma vol_add_pointBox [Fintype d] {x} : (A + pointBox x).vol = A.vol :=
  volOn_add_pointBox

lemma volOn_put_notMem (hi : i ∉ D) : (A.put i s).volOn D = A.volOn D :=
  volOn_congr fun _ hj => put_other (ne_of_mem_of_not_mem hj hi)

@[simp] lemma volOn_mix_self : (mix D A B).volOn D = A.volOn D :=
  volOn_congr fun _ => mix_mem

variable [DecidableEq d]

lemma volOn_factor (hi : i ∈ D) :
    A.volOn D = (A i).length * A.volOn (D.erase i) :=
  (Finset.mul_prod_erase _ (fun j => (A j).length) hi).symm

lemma volOn_put (hi : i ∈ D) :
    (A.put i s).volOn D = s.length * A.volOn (D.erase i) := by
  rw [volOn_factor hi, put_same, volOn_put_notMem (Finset.notMem_erase _ _)]

lemma volOn_split {T} (h : T ⊆ D) :
    A.volOn D = A.volOn T * A.volOn (D \ T) := by
  rw [mul_comm]
  exact (Finset.prod_sdiff h).symm

lemma volOn_mix {T} (h : T ⊆ D) :
    (mix T A B).volOn D = A.volOn T * B.volOn (D \ T) := by
  rw [volOn_split h, volOn_mix_self]
  exact congrArg (_ * ·) (volOn_congr fun i hi => mix_notMem (Finset.mem_sdiff.mp hi).2)

lemma vol_mix [Fintype d] :
    (mix D A B).vol = A.volOn D * B.volOn Dᶜ :=
  volOn_mix (Finset.subset_univ _)

end Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
