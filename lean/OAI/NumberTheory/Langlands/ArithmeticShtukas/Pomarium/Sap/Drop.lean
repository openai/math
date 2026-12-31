module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications PIT

variable {A X : Type} [Category.{0} A] [Category.{0} X]

structure Base (J : A ⥤ X) (S : X ⥤ X) (width : A → Qty) where
  load : A → A
  same v : width (load v) = width v
  iso (v : A) : S.obj (J.obj v) ≅ J.obj (load v)

structure Twist (J : A ⥤ X) (S S' : X ⥤ X) where
  b (v : A) : S.obj (S'.obj (J.obj v)) ≅ S'.obj (S.obj (J.obj v))
  natural {v w : A} (f : v ⟶ w) :
    S.map (S'.map (J.map f)) ≫ (b w).hom = (b v).hom ≫ S'.map (S.map (J.map f))

variable {M : Type} {J : A ⥤ X} {S S' T T' : X ⥤ X} {width : A → Qty}

def Twist.symm (t : Twist J S S') : Twist J S' S where
  b v := (t.b v).symm
  natural {v w} f := by
    rw [← cancel_epi (t.b v).hom, ← Category.assoc, ← t.natural]
    simp

structure Bright (D : Metal) {a b : D.C.Obj} (f : M → (a ⟶ b)) : Prop where
  src : D.price.Icc 0 0 a
  tgt : D.price.Icc 0 0 b
  det {Z : D.C.Obj} (hZ : D.price.Icc 0 0 Z) (g : b ⟶ Z) : (∀ m, f m ≫ g = 0) → g = 0

structure Drops (J : A ⥤ X) (β : M → (S ⟶ T))
    (D : Metal) (E : X ⥤ D.C.Obj) (Hot : A → Prop) where
  n : ℕ
  up {v : A} : Hot v → Fin n → (E.obj (S.obj (J.obj v)) ⟶ E.obj (J.obj v))
  down {v : A} : Hot v → Fin n → (E.obj (J.obj v) ⟶ E.obj (S.obj (J.obj v)))
  total {v : A} (hv : Hot v) : ∑ k, up hv k ≫ down hv k = 𝟙 _
  upNatural {v w : A} (hv : Hot v) (hw : Hot w) k (f : v ⟶ w) :
    E.map (S.map (J.map f)) ≫ up hw k = up hv k ≫ E.map (J.map f)
  downNatural {v w : A} (hv : Hot v) (hw : Hot w) k (f : v ⟶ w) :
    E.map (J.map f) ≫ down hw k = down hv k ≫ E.map (S.map (J.map f))
  bright {v : A} : Hot v → Bright D (fun m => E.map ((β m).app (J.obj v)))

variable {β' : M → (S' ⟶ T')} {D : Metal} {E : X ⥤ D.C.Obj} {Hot : A → Prop}

structure Carries (R : Base J S width) (t : Twist J S S')
    (β : M → (S ⟶ T)) (d : Drops J β' D E Hot) : Prop where
  ridesUp {v : A} (hv : Hot v) (hl : Hot (R.load v)) k :
    ∃ g, ∀ m, E.map ((β m).app (S'.obj (J.obj v))) ≫ g =
      (E.map (t.b v).hom ≫ E.map (S'.map (R.iso v).hom) ≫ d.up hl k ≫ E.map (R.iso v).inv) ≫
      E.map ((β m).app (J.obj v))
  ridesDown {v : A} (hv : Hot v) (hl : Hot (R.load v)) k :
    ∃ g, ∀ m, E.map ((β m).app (J.obj v)) ≫ g =
      (E.map (R.iso v).hom ≫ d.down hl k ≫ E.map (S'.map (R.iso v).inv) ≫ E.map (t.b v).inv) ≫
      E.map ((β m).app (S'.obj (J.obj v)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
