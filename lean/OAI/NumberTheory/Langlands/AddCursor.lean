module

public import OAI.NumberTheory.Langlands.UFrame.FixedLens
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Additive cursors

`c : E.AddCursor A` gives a sequence of additive labels representing the given one,
with a cursor (see `Lens`). Concrete uses:

* `R.addCursor` on the ultraproduct family lens (`R : Replica F`).
* `U.fixedCursor` on the lens `U.fixedLens`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab Filter

variable {I : Type} {F : LabelFamily I} {K : LabelKit}

namespace LabLens

/-- Additive labels with representatives in the lens. -/
structure AddCursor (E : LabLens F K) (A : ALab K) where
  seq : (i : I) → ALab (F.K i)
  eq : (fun i => (seq i).lab) = E.seq A.lab
  cls_add : let cls : ((i : I) → seq i) → A := (⟨_, eq⟩ : E.Cursor A.lab).cls
    ∀ x y, cls (x + y) = cls x + cls y

namespace AddCursor

variable {E : LabLens F K} {A B : ALab K} (c : E.AddCursor A)

abbrev cursor : E.Cursor A.lab := ⟨_, c.eq⟩

abbrev cls : ((i : I) → c.seq i) → A := c.cursor.cls

def clsHom : ((i : I) → c.seq i) →+ A :=
  AddMonoidHom.mk' _ c.cls_add

lemma cls_neg (x) : c.cls (-x) = -c.cls x := map_neg c.clsHom _
lemma cls_sub (x y) : c.cls (x - y) = c.cls x - c.cls y := map_sub c.clsHom _ _
lemma cls_zero : c.cls 0 = 0 := map_zero c.clsHom


abbrev prod (d : E.AddCursor B) : E.AddCursor (A.prod B) where
  seq i := (c.seq i).prod (d.seq i)
  eq := (c.cursor.prod d.cursor).eq
  cls_add := by
    intro _ x y
    change (c.cursor.prod d.cursor).cls _ =
      @Add.add (A.prod B) _ ((c.cursor.prod d.cursor).cls x) ((c.cursor.prod d.cursor).cls y)
    rw [Cursor.cls_prod, Cursor.cls_prod, Cursor.cls_prod]
    exact Prod.ext (c.cls_add (fun i => (x i).1) (fun i => (y i).1))
      (d.cls_add (fun i => (x i).2) (fun i => (y i).2))

open EN

lemma reps_neg : c.cursor.Reps c.cursor (negGate A) (fun i => negGate (c.seq i)) :=
  fun x => (c.cls_neg x).symm

lemma reps_shear {C : Lab K} {d : E.Cursor C} (f : Map C A.lab)
    (fs : (i : I) → Map (d.seq i) (c.seq i).lab)
    (hf : d.Reps c.cursor f (fun i => fs i)) :
    (d.prod c.cursor).Reps (d.prod c.cursor) (shear A f) (fun i => shear (c.seq i) (fs i)) := by
  intro x
  change shear A f ((d.prod c.cursor).cls x) = (d.prod c.cursor).cls _
  rw [Cursor.cls_prod, Cursor.cls_prod, shear_apply]
  dsimp only
  have e : f (d.cls (fun i => (x i).1)) = c.cursor.cls (fun i => fs i (x i).1) := hf _
  rw [e]
  exact Prod.ext rfl (c.cls_add (fun i => (x i).2) (fun i => fs i (x i).1)).symm

end AddCursor

end LabLens


/-- Additive cursor of a replica. -/
abbrev Replica.addCursor (R : Replica F) : F.lens.AddCursor R.obj where
  seq := R.seq
  eq := rfl
  cls_add := R.cls_add

/-- Constant finite additive label. -/
abbrev UFrame.fixedCursor (U : UFrame I) (A : ALab finiteKit) :
    U.fixedLens.AddCursor A where
  seq _ := A
  eq := rfl
  cls_add := by
    intro _ x y
    symm
    apply (UFrame.FixedLens.eq_val_iff (A := A.lab) U ..).mpr
    filter_upwards [UFrame.FixedLens.eventually_val (A := A.lab) U x,
      UFrame.FixedLens.eventually_val (A := A.lab) U y] with i hx hy
    exact congrArg₂ (fun x y : A => x+y) hx.symm hy.symm

end OAI.NumberTheory.Langlands
