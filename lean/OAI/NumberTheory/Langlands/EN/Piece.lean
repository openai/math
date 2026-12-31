module

public import OAI.NumberTheory.Langlands.EntropyGate

/-!
# Parts of a register

A `Piece A B` is a factor of `A` in explicitly chosen coordinates.
Operations reading a piece often depend only on the projection
(or its fiber partition), while others can use the chosen splitting.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit}

/-- Presentation of a register as the product of two registers,
the first of which is the piece of interest. -/
structure Piece (A B : Lab K) where
  rest : Lab K
  coord : Gate A (B.prod rest)

namespace Piece

variable {A B C D : Lab K}

/-- Project to the part of interest. -/
def proj (p : Piece A B) (a : A) : B := (p.coord a).1

instance : CoeFun (Piece A B) (fun _ => A → B) := ⟨proj⟩
attribute [coe] proj

lemma isMap (p : Piece A B) : IsMap A B p := p.coord.isMap.fst_comp

/-- Projection as a map. -/
def toMap (p : Piece A B) : Map A B := ⟨p, p.isMap⟩

lemma surjective (p : Piece A B) : Function.Surjective p := by
  intro b
  obtain ⟨c⟩ := (inferInstance : Nonempty p.rest)
  exact ⟨_, congrArg Prod.fst (p.coord.apply_symm_apply (b,c))⟩

lemma coord_fst (p : Piece A B) (a : A) : (p.coord a).1 = p a := rfl

@[simp] lemma apply_symm (p : Piece A B) (y : B.prod p.rest) :
    p (p.coord.symm y) = y.1 := congrArg Prod.fst (p.coord.apply_symm_apply y)

@[simp] lemma toMap_apply (p : Piece A B) (a : A) : p.toMap a = p a := rfl

/-- Complementary piece. -/
def compl (p : Piece A B) : Piece A p.rest := ⟨B, p.coord.trans (.swap ..)⟩

/-- The first factor. -/
def fst (A B : Lab K) : Piece (A.prod B) A := ⟨B, .refl _⟩

/-- The second factor. -/
def snd (A B : Lab K) : Piece (A.prod B) B := ⟨A, .swap ..⟩

/-- The whole register. -/
def all (A : Lab K) : Piece A A := ⟨K.unit, (Gate.prodUnit A).symm⟩

/-- The empty part. -/
def empty (A : Lab K) : Piece A K.unit := ⟨A, (Gate.unitProd A).symm⟩

/-- Pullback along a gate. -/
def pull (p : Piece A B) (e : Gate C A) : Piece C B := ⟨p.rest, e.trans p.coord⟩

/-- Take a smaller piece. -/
def comp (q : Piece B C) (p : Piece A B) : Piece A C :=
  ⟨q.rest.prod p.rest, p.coord.trans <| (q.coord.prod (.refl _)).trans (.assoc ..)⟩

/-- Change the names of values. -/
def relabel (p : Piece A B) (e : Gate B C) : Piece A C :=
  ⟨p.rest, p.coord.trans (e.prod (.refl _))⟩

/-- Product of pieces. -/
def prod (p : Piece A B) (q : Piece C D) : Piece (A.prod C) (B.prod D) :=
  ⟨p.rest.prod q.rest, (p.coord.prod q.coord).trans (.shuffle ..)⟩

lemma compl_apply (p : Piece A B) (a : A) : p.compl a = (p.coord a).2 := rfl

@[simp] lemma fst_apply (A B : Lab K) (x : A.prod B) : fst A B x = x.1 := rfl
@[simp] lemma snd_apply (A B : Lab K) (x : A.prod B) : snd A B x = x.2 := rfl
@[simp] lemma all_apply (A : Lab K) (x : A) : all A x = x := rfl
@[simp] lemma empty_apply (A : Lab K) (x : A) : empty A x = () := rfl

@[simp] lemma pull_apply (p : Piece A B) (e : Gate C A) (c : C) :
    p.pull e c = p (e c) := rfl

@[simp] lemma comp_apply (q : Piece B C) (p : Piece A B) (a : A) :
    q.comp p a = q (p a) := rfl

@[simp] lemma relabel_apply (p : Piece A B) (e : Gate B C) (a : A) :
    p.relabel e a = e (p a) := rfl

@[simp] lemma prod_apply (p : Piece A B) (q : Piece C D) (x : A.prod C) :
    p.prod q x = (p x.1, q x.2) := rfl

end Piece
end OAI.NumberTheory.Langlands.EN
