module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark

/-!
# From markers to pencils
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A tower width which is PD and also a rational width of the wall domain. -/
structure HMat.WallPD (A : HMat ℕ) (s : Finset ℕ) : Prop extends A.PD s where
  rat : A.EntriesIn qRat

def Pen.wallDom (s : Finset ℕ) : Set (HMat ℕ) := {A | A.WallPD s}

section
variable {A : HMat ℕ} {s : Finset ℕ}

lemma Pen.mem_wallDom : A ∈ wallDom s ↔ A.WallPD s := Iff.rfl

lemma HMat.WallPD.valid (ha : A.WallPD s) : (WallDom.rat s).Valid A := ⟨ha.on, ha.rat⟩
lemma HMat.WallPD.mem_wallDom (ha : A.WallPD s) : A ∈ Pen.wallDom s := ha
lemma HMat.WallPD.width (ha : A.WallPD s) : A.Width s := ha.toWidth

end

variable {T : Tower} {C : Sheet} {J : Type}

namespace WallRep

variable (W : WallRep C J) (m : MarkMap T C)

/-- Pencil of marker sections on a slice. -/
def markPen (s : Finset ℕ) (U : Set (HMat ℕ)) (b : HMat ℕ) : Pen T C :=
  .of s U (fun A => W.X (b+A)) (fun A B => m (B-A) (b+A))

@[simp] lemma markPen_supp (s U b) : (W.markPen m s U b).supp = s := rfl
@[simp] lemma markPen_dom (s U b) : (W.markPen m s U b).dom = U := rfl
@[simp] lemma markPen_obj (s U b A) : (W.markPen m s U b).obj A = W.X (b+A) := rfl

/-- Completion of the marker pencil over the wall-PD domain. -/
def wallPD (s : Finset ℕ) : Pen T C :=
  (W.markPen m s (Pen.wallDom s) 0).up

@[simp] lemma wallPD_supp (s) : (W.wallPD m s).supp = s := rfl

end WallRep

/-- Slice fits in the domain of marker laws. -/
structure WallDom.MarkSlice (D : WallDom) (P : HMat ℕ → Prop)
    (s : Finset ℕ) (U : Set (HMat ℕ)) (b : HMat ℕ) : Prop extends Pen.Widths s U where
  valid {A} : A ∈ U → D.Valid (b+A)
  sub {A B} : A ∈ U → B ∈ U → P (A-B)

end OAI.NumberTheory.BSD.RADCOM
