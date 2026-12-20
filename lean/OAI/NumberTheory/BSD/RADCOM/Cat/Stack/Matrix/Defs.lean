module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

/-!
# Operator matrices and partitions

Definitions for arrays over `W.End` and finite decompositions by endomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {W : C.Ob} {ι κ : Type*} [Finite ι] [Finite κ]

namespace Stack

/-- Arrow specified by a matrix over the endomorphism ring.
Intended when all parts in both stacks equal `W`. -/
def opMat (s : C.Stack ι) (t : C.Stack κ) (M : Matrix κ ι W.End) : C.Arr :=
  s.mat t (fun i j => (M i j).arr)

/-- Arrow specified by a row over the endomorphism ring. -/
def opRow (s : C.Stack ι) (r : ι → W.End) : C.Arr :=
  s.desc W (fun i => (r i).arr)

/-- Arrow specified by a column over the endomorphism ring. -/
def opCol (s : C.Stack ι) (r : ι → W.End) : C.Arr :=
  s.lift W (fun i => (r i).arr)

/-- Inverse to `opMat`, using the explicit part equalities. -/
def toOpMat (s : C.Stack ι) (t : C.Stack κ) (hs : ∀ i, s.part i = W)
    (ht : ∀ j, t.part j = W) (f : C.Arr) : Matrix κ ι W.End :=
  Matrix.of fun j i => ⟨t.pr j ⊚ f ⊚ s.inc i,
    ⟨(s.inc_on i).src.trans (hs i), (t.pr_on j).tgt.trans (ht j)⟩⟩

variable (s : C.Stack ι) (t : C.Stack κ) (M : Matrix κ ι W.End) (r : ι → W.End)

theorem opMat_on : s.opMat t M :ₒ s.total ⟶ t.total := ⟨rfl, rfl⟩
theorem opRow_on : s.opRow r :ₒ s.total ⟶ W := ⟨rfl, rfl⟩
theorem opCol_on : s.opCol r :ₒ W ⟶ s.total := ⟨rfl, rfl⟩

@[simp] theorem src_opMat : (s.opMat t M).src = s.total := rfl
@[simp] theorem tgt_opMat : (s.opMat t M).tgt = t.total := rfl
@[simp] theorem src_opRow : (s.opRow r).src = s.total := rfl
@[simp] theorem tgt_opRow : (s.opRow r).tgt = W := rfl
@[simp] theorem src_opCol : (s.opCol r).src = W := rfl
@[simp] theorem tgt_opCol : (s.opCol r).tgt = s.total := rfl

@[simp] theorem arr_toOpMat (hs : ∀ i, s.part i = W) (ht : ∀ j, t.part j = W)
    (f : C.Arr) (j i) :
    (s.toOpMat t hs ht f j i).arr = t.pr j ⊚ f ⊚ s.inc i := rfl

end Stack

namespace Ob

abbrev opMat (W : C.Ob) (M : Matrix κ ι W.End) : C.Arr :=
  (W.colsStack ι).opMat (W.colsStack κ) M

abbrev opRow (W : C.Ob) (r : ι → W.End) : C.Arr :=
  (W.colsStack ι).opRow r

abbrev opCol (W : C.Ob) (r : ι → W.End) : C.Arr :=
  (W.colsStack ι).opCol r

abbrev toOpMat (W : C.Ob) (κ ι : Type*) [Finite κ] [Finite ι] (f : C.Arr) :
    Matrix κ ι W.End :=
  (W.colsStack ι).toOpMat (W.colsStack κ) (fun _ => rfl) (fun _ => rfl) f

theorem opMat_on (W : C.Ob) (M : Matrix κ ι W.End) :
    W.opMat M :ₒ W.cols ι ⟶ W.cols κ := ⟨rfl, rfl⟩
theorem opRow_on (W : C.Ob) (r : ι → W.End) :
    W.opRow r :ₒ W.cols ι ⟶ W := ⟨rfl, rfl⟩
theorem opCol_on (W : C.Ob) (r : ι → W.End) :
    W.opCol r :ₒ W ⟶ W.cols ι := ⟨rfl, rfl⟩

/-- Partition by projectors. -/
structure Part (W : C.Ob) (ι : Type*) [Finite ι] where
  e : ι → W.End
  mul_self (i) : e i * e i = e i
  mul_of_ne {i j} : i ≠ j → e i * e j = 0
  sum [Fintype ι] : ∑ i, e i = 1

namespace Part

instance : CoeFun (Part W ι) (fun _ => ι → W.End) := ⟨e⟩

@[ext (iff := false)] theorem ext {P Q : Part W ι} (h : ∀ i, P i = Q i) : P = Q := by
  cases P; cases Q
  cases funext h
  rfl

def Stable (P : Part W ι) (U : C.Cut) : Prop :=
  ∀ i, (P i).arr.map U ≤ U

end Part

variable {X Y : C.Ob}

/-- Action on columns of a bundled map. -/
def Hom.cols (f : X.Hom Y) (ι : Type*) [Finite ι] : (X.cols ι).Hom (Y.cols ι) :=
  ⟨X.colsMap Y ι f.arr, ⟨rfl, rfl⟩⟩

theorem Hom.arr_cols (f : X.Hom Y) (ι : Type*) [Finite ι] :
    (f.cols ι).arr = X.colsMap Y ι f.arr := rfl

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
