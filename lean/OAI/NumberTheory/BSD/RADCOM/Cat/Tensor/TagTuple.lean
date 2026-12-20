module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TagLift
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
import Mathlib.Data.Finset.Sort

/-!
# Tensor tag strictification

Reindex by tuples of finite support, monoid pointwise.
Evaluation on the sorted list of the support; comparisons by unzip.
Objects tagged with distinct colors have disjoint supports.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

@[ext] structure TagTuple (D : Sheet) [D.Tensor] where
  supp : Finset ℝ
  col : ℝ → D.Ob
  off {r} : r ∉ supp → col r = 1

namespace TagTuple
variable {D : Sheet} [D.Tensor] (a b : TagTuple D)

instance : One (TagTuple D) := ⟨⟨∅, fun _ => 1, fun _ => rfl⟩⟩

instance : Mul (TagTuple D) where
  mul a b := ⟨a.supp ∪ b.supp, fun i => a.col i * b.col i, fun h => by
    obtain ⟨h₁,h₂⟩ := Finset.notMem_union.mp h
    rw [a.off h₁, b.off h₂, one_mul]⟩

@[simp] theorem supp_one : (1 : TagTuple D).supp = ∅ := rfl
@[simp] theorem supp_mul : (a*b).supp = a.supp ∪ b.supp := rfl
@[simp] theorem col_one : (1 : TagTuple D).col = fun _ => 1 := rfl
@[simp] theorem col_mul : (a*b).col = fun i => a.col i * b.col i := rfl

instance : Monoid (TagTuple D) where
  one_mul _ := by apply ext <;> simp
  mul_one _ := by apply ext <;> simp
  mul_assoc _ _ _ := by apply ext <;> simp [mul_assoc, Finset.union_assoc]

def obj : D.Ob := a.supp.sort.ten a.col

def split : D.Arr := unzipWord (a*b).supp.sort a.col b.col

theorem ten_filter (l : List ℝ) {s : Finset ℝ} (ha : a.supp ⊆ s) :
    (l.filter (· ∈ s)).ten a.col = l.ten a.col := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp [h, ih]
    · simp [h, ih, a.off (mt (@ha i) h)]

theorem unzip_filter (l : List ℝ) {s : Finset ℝ}
    (ha : a.supp ⊆ s) (hb : b.supp ⊆ s) :
    unzipWord (l.filter (· ∈ s)) a.col b.col = unzipWord l a.col b.col := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp [h, unzipWord_cons, ten_filter a l ha, ten_filter b l hb, ih]
    · simp [h, unzipWord_cons, ih, a.off (mt (@ha i) h), b.off (mt (@hb i) h), id_one]

theorem sort_sub {s t : Finset ℝ} (h : s ⊆ t) : s.sort = t.sort.filter (· ∈ s) := by
  apply s.sortedLT_sort.pairwise.eq_of_mem_iff (t.sortedLT_sort.pairwise.filter _)
  intro i
  simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hi => ⟨h hi, hi⟩, And.right⟩

theorem obj_eq {s : Finset ℝ} (ha : a.supp ⊆ s) :
    a.obj = s.sort.ten a.col := by
  rw [obj, sort_sub ha, ten_filter a _ (by exact fun _ h => h)]

theorem split_eq {s : Finset ℝ} (ha : a.supp ⊆ s) (hb : b.supp ⊆ s) :
    a.split b = unzipWord s.sort a.col b.col := by
  rw [split, supp_mul, sort_sub (Finset.union_subset ha hb)]
  exact unzip_filter a b _ Finset.subset_union_left Finset.subset_union_right

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := 1
  split := split
  unit_on := by simp [obj]
  split_on a b := by
    rw [a.obj_eq (s := a.supp ∪ b.supp) Finset.subset_union_left,
        b.obj_eq (s := a.supp ∪ b.supp) Finset.subset_union_right]
    exact unzipWord_on ..
  unit_iso := by wt
  split_iso _ _ _ _ := iso_unzipWord ..
  split_one_mul a _ := by simp [split, obj]
  split_mul_one a _ := by simp [split, obj]

  split_assoc a b c _ _ _ := by
    let s := a.supp ∪ b.supp ∪ c.supp
    have ha : a.supp ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hb : b.supp ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    have hc : c.supp ⊆ s := Finset.subset_union_right
    rw [a.obj_eq ha, c.obj_eq hc, a.split_eq b ha hb, b.split_eq c hb hc,
        (a*b).split_eq c (Finset.union_subset ha hb) hc,
        a.split_eq (b*c) ha (Finset.union_subset hb hc)]
    exact unzipWord_assoc ..

theorem comm (h : ∀ i, (a.col i).Apart (b.col i)) : a*b = b*a :=
  ext (Finset.union_comm ..) (funext fun i => (h i).commute.eq)

theorem swap (h : ∀ i, (a.col i).Apart (b.col i)) :
    a.obj.swap b.obj ⊚ a.split b = b.split a := by
  have key (l : List ℝ) :
      l.ten (fun i => (a.col i).swap (b.col i)) =
      (l.ten (fun i => b.col i * a.col i)).id := by
    induction l with
    | nil => simp [id_one]
    | cons i l ih =>
      rw [List.ten_cons, List.ten_cons, ih, h i, (h i).commute.eq, ← id_mul]
  have ha : a.supp ⊆ a.supp ∪ b.supp := Finset.subset_union_left
  have hb : b.supp ⊆ a.supp ∪ b.supp := Finset.subset_union_right
  rwₒ [a.obj_eq ha, b.obj_eq hb, a.split_eq b ha hb, b.split_eq a hb ha,
    unzipWord_swap, key, comp_id]

def single (X : D.Ob) (r : ℝ) : TagTuple D where
  supp := {r}
  col i := if i = r then X else 1
  off h := ite_eq_right (by simpa using h)

theorem obj_single (X : D.Ob) (r : ℝ) : (single X r).obj = X := by
  simp [obj, single]

theorem apart_single (X Y : D.Ob) {r s : ℝ} (h : r ≠ s) (i : ℝ) :
    ((single X r).col i).Apart ((single Y s).col i) := by
  by_cases e : i = r
  · subst i; simp [single, h]
  · simp [single, e]

def t : TagData (obj (D := D)) splits.split where
  tag a r := single a.obj r
  enter a _ := a.obj.id
  enter_on _ _ := by rw [obj_single]; wt
  enter_iso _ _ := by wt
  comm _ _ _ _ h := comm _ _ (apart_single _ _ h)
  swap _ _ _ _ h := swap _ _ (apart_single _ _ h)

end TagTuple

open TagTuple in
public theorem exists_tagged (D : Sheet) [D.Ab] [D.Tensor] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,_⟩ := D.exists_tagged_of_labels
    obj splits t
    (fun X => ⟨single X 0, X.id, by rw [obj_single]; wt, by wt⟩)
    (single 0 0) (by rw [obj_single, full_zero])
  exact ⟨C,ca,ct,cg,F,ft,fp,fs,e⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
