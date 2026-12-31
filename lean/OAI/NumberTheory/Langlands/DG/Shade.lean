module

public import OAI.NumberTheory.Langlands.DG.AnchorSpot
public import OAI.NumberTheory.Langlands.DG.Shape.ShapeMark

/-! Extend a binary operation (or associator) in the last variable only. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open Shape

variable {A B C D E F : DGCat.{0}}

namespace Bia

variable (f : Bia A B C) (R : Shape)

-- Via choice to reduce unfolding in packaged identities.
theorem shade_exists :
    ∃ g, Anchor.Binary (Anchor.one A) (Anchor.std R B) (Anchor.std R C) (markK R) f g :=
  ⟨_, Anchor.is_binary ..⟩

def shade : Bia A (R ⤇ B) (R ⤇ C) :=
  (shade_exists f R).choose

theorem shade_lifts :
    Anchor.Binary (Anchor.one _) (Anchor.std ..) (Anchor.std ..) (markK R) f (f.shade R) :=
  (shade_exists f R).choose_spec

variable {R}

theorem shade_obj (x : A.Obj) (y : Diag R B) :
    (f.shade R).obj x y = (f.left x).comp y :=
  ((f.shade_lifts R).vert x y).trans
    (f.box_inr ((Anchor.one A).atObj x) y one.v)

theorem shade_ob (x : A.Obj) (y : Diag R B) (i : R.Obj) :
    ((f.shade R).obj x y).ob i = f.obj x (y.ob i) := by
  rw [shade_obj]; rfl

theorem shade_tip (x : Cord A) (y : Cord (R ⤇ B)) (i : R.Obj) :
    ((f.shade R).twin x y).tip i = f.twin x (y.tip i) := by
  have h := (f.shade_lifts R).pin_wire (i := one.v) (j := i) (k := i) rfl x y
  rw [Anchor.pin_one, Anchor.pin_std, Anchor.pin_std, Strict.id_wire] at h
  exact h

end Bia

namespace Cell3

variable (a : Cell3 A B C F) (R : Shape)

theorem shade_exists :
    ∃ b, Anchor.LiftThree (Anchor.one A) (Anchor.one B) (Anchor.std R C) (Anchor.std R F)
      diagOne (markK R) a b :=
  ⟨_, Anchor.is_liftThree ..⟩

def shade : Cell3 A B (R ⤇ C) (R ⤇ F) :=
  (shade_exists a R).choose

theorem shade_lifts :
    Anchor.LiftThree (Anchor.one _) (Anchor.one _) (Anchor.std ..) (Anchor.std ..)
      diagOne (markK R) a (a.shade R) :=
  (shade_exists a R).choose_spec

theorem shade_tip (x : A.Obj) (y : B.Obj) (z : Diag R C) (i : R.Obj) :
    ((a.shade R).point x y z).tip i = a.point x y (z.ob i) := by
  have h := (a.shade_lifts R).pin_at (i := one.v) (j := one.v) (k := i)
    (l := one.v) (v := i) rfl rfl x y z
  rw [Anchor.pin_one, Anchor.pin_one, Anchor.pin_std, Anchor.pin_std] at h
  exact h

end Cell3

theorem AssCell.shade {m : Bia A B D} {n : Bia D C F} {p : Bia B C E} {q : Bia A E F}
    {a : Cell3 A B C F} (g : AssCell m n p q a) (R : Shape) :
    AssCell m (n.shade R) (p.shade R) (q.shade R) (a.shade R) :=
  (a.shade_lifts R).assoc (coassoc_mark R) (Anchor.binary_one m)
    (n.shade_lifts R) (p.shade_lifts R) (q.shade_lifts R) g

end OAI.NumberTheory.Langlands.DG
