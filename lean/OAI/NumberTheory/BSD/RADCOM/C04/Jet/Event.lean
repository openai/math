module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.UpperLower.Basic

/-!
# Jet events and axis masks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set

/-- Event for portrait tests: thickness and axis ages. -/
abbrev Event (ι : Type*) := Set (ℝ × (ι → ℝ))

variable {ι : Type*}

/-- Ignore ages on unused axes. -/
def ReadsOnly (U : Event ι) (I : Set ι) : Prop :=
  ∀ ⦃u y z⦄, EqOn y z I → (u, y) ∈ U → (u, z) ∈ U

/-- Open range of expected axis ages (midpoints). -/
def indoor (a : ι → ℝ) (y : ι → ℝ) : Prop :=
  ∀ i, y i ∈ Ioo 0 (a i)

/-- Depth claim: on relevant range, event confines tested axes. -/
def Within (h : ℝ) (a : ι → ℝ) (U : Event ι) (I : Set ι) (d : ι → ℝ) : Prop :=
  ∀ u ∈ Ioc 0 h, ∀ y, indoor a y → (u, y) ∈ U → ∀ i ∈ I, y i ≤ d i

def axisTest (i : ι) (d : ℝ) : Event ι :=
  {x | x.2 i ≤ d}

def ageTest (t : ℝ) : Event ι :=
  {x | x.1 ≤ t}

section
variable [Fintype ι]

def pureTest (b : ι → ℝ) (t : ℝ) : Event ι :=
  {x | ∑ i, b i * x.2 i < t}

def levelTest (b : ι → ℝ) (t : ℝ) : Event ι :=
  {x | x.1 + ∑ i, b i * x.2 i < t}

end

namespace ReadsOnly

variable {U V : Event ι} {I J : Set ι}

lemma iff (h : ReadsOnly U I) {u : ℝ} {y z : ι → ℝ} (e : EqOn y z I) :
    (u, y) ∈ U ↔ (u, z) ∈ U :=
  ⟨h e, h e.symm⟩

lemma mono (h : ReadsOnly U I) (hI : I ⊆ J) : ReadsOnly U J :=
  fun _ _ _ e => h (e.mono hI)

lemma univ (I : Set ι) : ReadsOnly univ I :=
  fun _ _ _ _ _ => trivial

lemma empty (I : Set ι) : ReadsOnly ∅ I :=
  fun _ _ _ _ => False.elim

lemma inter (h : ReadsOnly U I) (h' : ReadsOnly V I) :
    ReadsOnly (U ∩ V) I :=
  fun _ _ _ e m => ⟨h e m.1, h' e m.2⟩

lemma union (h : ReadsOnly U I) (h' : ReadsOnly V I) :
    ReadsOnly (U ∪ V) I :=
  fun _ _ _ e => Or.imp (h e) (h' e)

end ReadsOnly

lemma readsOnly_univ (U : Event ι) : ReadsOnly U univ := by
  intro _ y z h
  exact (show y = z from funext fun i => h (mem_univ i)) ▸ id

lemma mem_axisTest {i : ι} {d : ℝ} {x} : x ∈ axisTest i d ↔ x.2 i ≤ d :=
  Iff.rfl

lemma mem_ageTest {t : ℝ} {x} : x ∈ (ageTest t : Event ι) ↔ x.1 ≤ t :=
  Iff.rfl

lemma readsOnly_axisTest {i : ι} {I : Set ι} (hi : i ∈ I) (d : ℝ) :
    ReadsOnly (axisTest i d) I := by
  intro u y z e
  simp [mem_axisTest, e hi]

lemma readsOnly_ageTest (I : Set ι) (t : ℝ) : ReadsOnly (ageTest t) I :=
  fun _ _ _ _ => id

lemma lower_axisTest (i : ι) (d : ℝ) : IsLowerSet (axisTest i d) :=
  fun _ _ h => le_trans (h.2 i)

lemma lower_ageTest (t : ℝ) : IsLowerSet (ageTest t : Event ι) :=
  fun _ _ h => le_trans h.1

lemma monotone_axisTest (i : ι) : Monotone (axisTest i) :=
  fun _ _ h _ m => le_trans m h

lemma monotone_ageTest : Monotone (ageTest (ι := ι)) :=
  fun _ _ h _ m => le_trans m h

variable [Fintype ι] {b : ι → ℝ}

lemma mem_pureTest {t x} : x ∈ pureTest b t ↔ ∑ i, b i * x.2 i < t := Iff.rfl

lemma mem_levelTest {t x} : x ∈ levelTest b t ↔ x.1 + ∑ i, b i * x.2 i < t := Iff.rfl

lemma bill_congr {I : Set ι} (h : ∀ i, b i ≠ 0 → i ∈ I) {y z : ι → ℝ} (e : EqOn y z I) :
    ∑ i, b i * y i = ∑ i, b i * z i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : b i = 0
  · simp [hi]
  · rw [e (h i hi)]

lemma readsOnly_pureTest {I : Set ι} (h : ∀ i, b i ≠ 0 → i ∈ I) (t) :
    ReadsOnly (pureTest b t) I := by
  intro u y z e
  simp [mem_pureTest, bill_congr h e]

lemma readsOnly_levelTest {I : Set ι} (h : ∀ i, b i ≠ 0 → i ∈ I) (t) :
    ReadsOnly (levelTest b t) I := by
  intro u y z e
  simp [mem_levelTest, bill_congr h e]

lemma bill_mono (hb : 0 ≤ b) {y z : ι → ℝ} (h : y ≤ z) :
    ∑ i, b i * y i ≤ ∑ i, b i * z i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hb i)

lemma lower_pureTest (hb : 0 ≤ b) (t) : IsLowerSet (pureTest b t) :=
  fun _ _ h => lt_of_le_of_lt (bill_mono hb h.2)

lemma lower_levelTest (hb : 0 ≤ b) (t) : IsLowerSet (levelTest b t) :=
  fun _ _ h => lt_of_le_of_lt (add_le_add h.1 (bill_mono hb h.2))

lemma monotone_pureTest (b : ι → ℝ) : Monotone (pureTest b) :=
  fun _ _ h _ m => lt_of_lt_of_le m h

lemma monotone_levelTest (b : ι → ℝ) : Monotone (levelTest b) :=
  fun _ _ h _ m => lt_of_lt_of_le m h

lemma bill_nonneg (hb : 0 ≤ b) {y : ι → ℝ} (hy : 0 ≤ y) :
    0 ≤ ∑ i, b i * y i :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hy i)

lemma le_bill (hb : 0 ≤ b) {y : ι → ℝ} (hy : 0 ≤ y) (i : ι) :
    b i * y i ≤ ∑ j, b j * y j :=
  Finset.single_le_sum (f := fun j => b j * y j)
    (fun j _ => mul_nonneg (hb j) (hy j)) (Finset.mem_univ i)

lemma within_levelTest (hb : 0 ≤ b) {h t : ℝ} {a d : ι → ℝ} {I : Set ι}
    (hd : ∀ i ∈ I, a i ≤ d i ∨ t ≤ b i * d i) :
    Within h a (levelTest b t) I d := by
  intro u hu y hy mem i hi
  rcases hd i hi with ai | di
  · exact (hy i).2.le.trans ai
  have : b i * y i < b i * d i :=
    ((le_bill hb (fun i => (hy i).1.le) i).trans (le_add_of_nonneg_left hu.1.le)).trans_lt
      (lt_of_lt_of_le mem di)
  exact (lt_of_mul_lt_mul_left this (hb i)).le

end OAI.NumberTheory.BSD.RADCOM.Jet
