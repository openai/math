module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

/-!
# Cuts of a product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet} (H F G : Pen T C)
variable (D E : Set (HMat ℕ)) (X Y Z : HMat ℕ → C.Cut) (R : HMat ℕ → HMat ℕ → C.Cut)

/-- A lex cut with prescribed split values. -/
structure LexBoxCut : Prop extends H.LexCut Z where
  split {u v} : u ∈ D → v ∈ E → Z (u+v) = R u v

/-- A flat cut with prescribed split values. -/
structure FlatBoxCut : Prop extends H.FlatCut Z where
  split {u v} : u ∈ D → v ∈ E → Z (u+v) = R u v

lemma FlatBoxCut.lex {H : Pen T C} {D E Z R} (h : H.FlatBoxCut D E Z R) :
    H.LexBoxCut D E Z R := ⟨h.toLexCut, h.split⟩

/-- Extend a cut from split widths. -/
def boxCut : HMat ℕ → C.Cut :=
  H.closeCut (boxDom D E) (uncurryBox D E R)


variable [C.Tensor] [C.Rectangle]

/-- Rectangle in a joint pencil. -/
def productCut : HMat ℕ → C.Cut :=
  H.boxCut F.dom G.dom (fun u v => X u * Y v)

/-- Cross (kernel for the rectangle of quotients). -/
def crossCut : HMat ℕ → C.Cut :=
  H.boxCut F.dom G.dom (fun u v => (F.obj u).cross (G.obj v) (X u) (Y v))

/-- Cylinder: add a spectator factor on the right. -/
def cylR : HMat ℕ → C.Cut :=
  H.productCut F G X G.full

/-- Cylinder: add a spectator factor on the left. -/
def cylL : HMat ℕ → C.Cut :=
  H.productCut F G F.full Y

end OAI.NumberTheory.BSD.RADCOM.Pen
