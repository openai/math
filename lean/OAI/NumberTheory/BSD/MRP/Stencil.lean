module

public import OAI.NumberTheory.BSD.MRP.Span
public import OAI.NumberTheory.BSD.Cat.Tensor
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj

namespace OAI.NumberTheory.BSD.MRP

variable {C : Stage} {S R : Type}

/-- A grading stencil on Y, given by filtrations presented in each sector. -/
structure Stencil (Y : C.Obj) (ok : R → S → Prop) where
  sector (s : S) : SpanFil Y {r // ok r s}

namespace Stencil
variable {Y : C.Obj} {ok : R → S → Prop} (D : Stencil Y ok)

/-- All the individual filtration presentations are valid. -/
def Valid [C.Full] [Preorder R] : Prop :=
  ∀ s, (D.sector s).Valid

@[implicit_reducible]
def source (r : R) (a : {s // ok r s}) : C.Obj :=
  (D.sector a).pre ⟨r, a.property⟩

@[implicit_reducible]
def target (r : R) (a : {s // ok r s}) : C.Obj :=
  (D.sector a).layer ⟨r, a.property⟩

def left (r : R) (a : {s // ok r s}) : D.source r a ⟶ₒ Y :=
  (D.sector a).incl _

def right (r : R) (a : {s // ok r s}) : D.source r a ⟶ₒ D.target r a :=
  (D.sector a).proj _

variable [C.Tensor] (X : S → C.Obj)

/-- Compatible sectors tensored with the corresponding span sources. -/
@[implicit_reducible]
def sources (r : R) (a : {s // ok r s}) : C.Obj :=
  X a ⊗ₒ D.source r a

/-- Compatible sectors tensored with the corresponding layers. -/
@[implicit_reducible]
def lanes (r : R) (a : {s // ok r s}) : C.Obj :=
  X a ⊗ₒ D.target r a

variable [Finite S]

open Classical in
/-- Overall presentation of the record filtration. -/
@[implicit_reducible]
def span : SpanFil (C.pi X ⊗ₒ Y) R where
  pre r := C.pi (D.sources X r)
  layer r := C.pi (D.lanes X r)
  incl r := Hom.descPi fun a => single X a.val ⊗ₕ D.left r a
  proj r := Hom.piMap fun a => (X a.val).id ⊗ₕ D.right r a

lemma span_incl [inst : DecidableEq S] (r : R) :
    (D.span X).incl r =
      Hom.descPi (fun a : {s // ok r s} => single X a.val ⊗ₕ D.left r a) := by
  rw [Subsingleton.elim inst (fun x y => Classical.propDecidable (x = y))]
  rfl

lemma span_incl_single [DecidableEq S] (r : R)
    [DecidableEq {s // ok r s}] (a : {s // ok r s}) :
    (D.span X).incl r ∘ₒ single (D.sources X r) a =
      single X a.val ⊗ₕ D.left r a := by
  rw [D.span_incl]
  exact Hom.ext (Hom.descPi_single _ a)

lemma span_proj (r : R) :
    (D.span X).proj r =
      Hom.piMap (fun a : {s // ok r s} => (X a.val).id ⊗ₕ D.right r a) := rfl

variable [C.Full] [Preorder R] {X}

/-- Extend the cut by Y and grade it at record r. -/
def gradeCut (U : (C.pi X).Cut) (r : R) : (C.pi (D.lanes X r)).Cut :=
  (D.span X).gradeCut r (Y.tensRight.cut U)

/-- Extend the flag by Y and grade it at record r. -/
def grade (F : ShaFiniteness.F (C.pi X).Cut) (r : R) : ShaFiniteness.F (C.pi (D.lanes X r)).Cut :=
  (D.span X).gradeFlag r (pushF Y.tensRight.cut F)

end Stencil
end OAI.NumberTheory.BSD.MRP
