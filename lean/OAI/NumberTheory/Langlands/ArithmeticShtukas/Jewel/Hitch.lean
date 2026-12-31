module

public import OAI.NumberTheory.Langlands.DG.QuiverRep

/-! # Zigzag in a graph representation -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open CategoryTheory DG

inductive Hitch {G : Graph} {C : Type*} [Category* C]
    (R : G.Rep C) : (x y : G.Obj) → (R.obj x ≅ R.obj y) → Prop
  | link {x y} (g : G.edge x y) {a} (e : R.map g = a.hom) : Hitch R x y a
  | refl {x} : Hitch R x x (Iso.refl (R.obj x))
  | symm {x y a} : Hitch R x y a → Hitch R y x a.symm
  | trans {x y z a b} : Hitch R x y a → Hitch R y z b → Hitch R x z (a ≪≫ b)

variable {G : Graph} {C : Type*} [Category* C] {R : G.Rep C}

theorem Hitch.transfer {Z : C}
    (p : ∀ x, (R.obj x ⟶ Z) → Prop)
    (edge : ∀ x y (g : G.edge x y), IsIso (R.map g) →
      ∀ t, p x (R.map g ≫ t) ↔ p y t)
    {x y a} (h : Hitch R x y a) (t : R.obj y ⟶ Z) :
    p x (a.hom ≫ t) ↔ p y t := by
  induction h with
  | link g e =>
    rw [← e]
    exact edge _ _ g (by rw [e]; infer_instance) t
  | refl => simp
  | symm _ ih => rw [← ih, Iso.symm_hom, Iso.hom_inv_id_assoc]
  | trans _ _ ih jh => rw [Iso.trans_hom, Category.assoc, ih, jh]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
