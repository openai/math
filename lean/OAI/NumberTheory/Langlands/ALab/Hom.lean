module

public import OAI.NumberTheory.Langlands.Additive

/-!
# Homomorphisms of additive labels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ALab.Hom

variable {K : LabelKit} {A B : ALab K}

instance : Add (Hom A B) where
  add f g := ⟨f.addHom + g.addHom, f.isMap.add B g.isMap⟩

instance : Neg (Hom A B) where
  neg f := ⟨-f.addHom, f.isMap.neg B⟩

instance : Sub (Hom A B) where
  sub f g := ⟨f.addHom - g.addHom, f.isMap.sub B g.isMap⟩

instance : AddCommGroup (Hom A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext fun x => add_assoc (f x) (g x) (h x)
  add_comm f g := ext fun x => add_comm (f x) (g x)
  zero_add f := ext fun x => zero_add (f x)
  add_zero f := ext fun x => add_zero (f x)
  neg_add_cancel f := ext fun x => neg_add_cancel (f x)
  sub_eq_add_neg f g := ext fun x => sub_eq_add_neg (f x) (g x)

@[simp] theorem add_apply (f g : Hom A B) (x : A) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : Hom A B) (x : A) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : Hom A B) (x : A) : (f - g) x = f x - g x := rfl

/-- First-coordinate inclusion. -/
def inl (A B : ALab K) : Hom A (A.prod B) := pair (.id A) 0
/-- Second-coordinate inclusion. -/
def inr (A B : ALab K) : Hom B (A.prod B) := pair 0 (.id B)

@[simp] theorem inl_apply (A B : ALab K) (x : A) : inl A B x = (x, 0) := rfl
@[simp] theorem inr_apply (A B : ALab K) (y : B) : inr A B y = (0, y) := rfl

end OAI.NumberTheory.Langlands.ALab.Hom
