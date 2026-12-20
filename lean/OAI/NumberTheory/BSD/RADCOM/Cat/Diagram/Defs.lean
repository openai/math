module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-!
# Quiver diagrams: raw interface

For a directed graph `N` and a sheet `C`, we define tables of objects
(at vertices) and arrows (at edges). Well-typedness is expressed by the
predicate `Table.Valid`, and morphisms use a similar predicate on
families of arrows. Thus in ultralimit constructions, one can even work
with component data satisfying such conditions only in the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- A small directed multigraph (loops allowed). -/
structure Net where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- A raw diagram in `C` of shape `N`. -/
@[ext (iff := false)]
structure Table (C : Sheet) (N : Net) where
  obj : N.V → C.Ob
  arr : N.E → C.Arr

namespace Table
variable {C : Sheet} {N : Net}

/-- Edges have the right endpoints. -/
def Valid (X : C.Table N) : Prop :=
  ∀ e, X.arr e :ₒ X.obj (N.src e) ⟶ X.obj (N.tgt e)

/-- A morphism (assumes both diagrams valid). -/
structure IsHom (X Y : C.Table N) (f : N.V → C.Arr) : Prop where
  on (i) : f i :ₒ X.obj i ⟶ Y.obj i
  comm (e) : f (N.tgt e) ⊚ X.arr e = Y.arr e ⊚ f (N.src e)

/-- A pointwise cut stable under edges. -/
structure IsCut (X : C.Table N) (U : N.V → C.Cut) : Prop where
  le (i) : U i ≤ (X.obj i).full
  stable (e) : (X.arr e).map (U (N.src e)) ≤ U (N.tgt e)

instance : Zero (C.Table N) := ⟨⟨fun _ => 0, fun _ => (0 : C.Ob).id⟩⟩

instance : HasPlus (C.Table N) :=
  ⟨fun X Y => ⟨fun i => X.obj i ⊞ Y.obj i, fun e => X.arr e ⊞ Y.arr e⟩⟩

@[simp] lemma obj_zero (i) : (0 : C.Table N).obj i = 0 := rfl
@[simp] lemma arr_zero (e) : (0 : C.Table N).arr e = (0 : C.Ob).id := rfl
@[simp] lemma obj_plus (X Y : C.Table N) (i) :
    (X ⊞ Y).obj i = X.obj i ⊞ Y.obj i := rfl
@[simp] lemma arr_plus (X Y : C.Table N) (e) :
    (X ⊞ Y).arr e = X.arr e ⊞ Y.arr e := rfl

lemma valid_zero : (0 : C.Table N).Valid := fun _ => ⟨rfl, rfl⟩

end Table

end OAI.NumberTheory.BSD.RADCOM.Sheet
