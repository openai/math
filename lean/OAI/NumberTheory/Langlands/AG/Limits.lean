module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Explicit products and pullbacks of spaces
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
namespace Space

variable {k : Type} [CommRing k]

variable (k) in
/-- Terminal object in `Space k`. -/
@[simps]
def pt : Space k where
  obj _ := Unit
  map _ _ := ()
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Map to terminal object -/
@[simps]
def toPt (X : Space k) : X ⟶ pt k where
  app _ := ()
  naturality _ _ := rfl

instance (X : Space k) : Unique (X ⟶ pt k) where
  default := toPt X
  uniq _ := rfl

instance (A : CommAlgCat.{0} k) : Unique ((pt k) A) where
  default := ()
  uniq _ := rfl

/-- Product of spaces -/
@[simps]
def prod (X Y : Space k) : Space k where
  obj A := X A × Y A
  map φ x := (X.map φ x.1, Y.map φ x.2)
  map_id x := by simp
  map_comp φ ψ x := by simp

end Space

scoped infixr:40 " ×ₛ " => Space.prod

namespace Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

/-- First projection -/
@[simps]
def prod.fst : X ×ₛ Y ⟶ X where
  app x := x.1
  naturality _ _ := rfl

/-- Second projection -/
@[simps]
def prod.snd : X ×ₛ Y ⟶ Y where
  app x := x.2
  naturality _ _ := rfl


set_option backward.isDefEq.respectTransparency.types false in
/-- Pair morphisms -/
@[simps]
def prod.lift (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ×ₛ Z where
  app x := (f.app x, g.app x)
  naturality _ _ := by simp

@[simp]
lemma prod.lift_fst (f : X ⟶ Y) (g : X ⟶ Z) : prod.lift f g ≫ prod.fst = f := rfl

@[simp]
lemma prod.lift_snd (f : X ⟶ Y) (g : X ⟶ Z) : prod.lift f g ≫ prod.snd = g := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Map on products -/
@[simps]
def prod.map (f : W ⟶ Y) (g : X ⟶ Z) : W ×ₛ X ⟶ Y ×ₛ Z where
  app x := (f.app x.1, g.app x.2)
  naturality _ _ := by simp

/-- Pullback. Points: pairs `(x,y)` such that `f.app x = g.app y`. -/
@[simps obj map]
def pb (f : X ⟶ Z) (g : Y ⟶ Z) : Space k where
  obj A := {p : X A × Y A // f.app p.1 = g.app p.2}
  map φ p := ⟨(X.map φ p.val.1, Y.map φ p.val.2), by simp [p.property]⟩
  map_id _ := by simp
  map_comp _ _ _ := by simp

/-- First projection -/
@[simps]
def pb.fst (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ X where
  app p := p.val.1
  naturality _ _ := rfl


/-- Second projection -/
@[simps]
def pb.snd (f : X ⟶ Z) (g : Y ⟶ Z) : pb f g ⟶ Y where
  app p := p.val.2
  naturality _ _ := rfl

lemma pb.condition (f : X ⟶ Z) (g : Y ⟶ Z) :
    pb.fst f g ≫ f = pb.snd f g ≫ g :=
  hom_ext fun _ p => p.property

set_option backward.isDefEq.respectTransparency.types false in
/-- Map to pullback -/
@[simps app]
def pb.lift {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) : W ⟶ pb f g where
  app w := ⟨(a.app w, b.app w), congrArg (·.app w) h⟩
  naturality _ _ := by simp

@[simp]
lemma pb.lift_fst {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) : pb.lift a b h ≫ pb.fst f g = a := rfl

@[simp]
lemma pb.lift_snd {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) : pb.lift a b h ≫ pb.snd f g = b := rfl


lemma pb.hom_ext {f : X ⟶ Z} {g : Y ⟶ Z} {a b : W ⟶ pb f g}
    (h : a ≫ pb.fst f g = b ≫ pb.fst f g)
    (h' : a ≫ pb.snd f g = b ≫ pb.snd f g) : a = b :=
  Space.hom_ext fun _ x =>
    Subtype.ext <| Prod.ext (congrArg (·.app x) h) (congrArg (·.app x) h')

lemma pb.isPullback (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pb.fst f g) (pb.snd f g) f g :=
  .mk' (pb.condition f g) (fun _ _ _ => pb.hom_ext)
    (fun _ a b h => ⟨pb.lift a b h, rfl, rfl⟩)

lemma prod.hom_ext {a b : X ⟶ Y ×ₛ Z}
    (h : a ≫ prod.fst = b ≫ prod.fst)
    (h' : a ≫ prod.snd = b ≫ prod.snd) : a = b :=
  Space.hom_ext fun _ x => Prod.ext (congrArg (·.app x) h) (congrArg (·.app x) h')

lemma prod.isPullback (X Y : Space k) :
    IsPullback (prod.fst (Y := Y)) prod.snd (toPt X) (toPt Y) :=
  .mk' rfl (fun _ _ _ => prod.hom_ext) (fun _ a b _ => ⟨prod.lift a b, rfl, rfl⟩)

variable {ι : Type} {F G : ι → Space k}

/-- Product over a family -/
@[simps obj map]
def pi (F : ι → Space k) : Space k where
  obj A := ∀ i, F i A
  map φ x i := (F i).map φ (x i)
  map_id _ := by simp
  map_comp _ _ _ := by simp


/-- Projection -/
@[simps]
def pi.π (F : ι → Space k) (i : ι) : pi F ⟶ F i where
  app x := x i
  naturality _ _ := rfl

/-- Map into product -/
@[simps app]
def pi.lift (f : ∀ i, X ⟶ F i) : X ⟶ pi F where
  app x i := (f i).app x
  naturality _ _ := by funext; simp

@[simp] lemma pi.lift_π (f : ∀ i, X ⟶ F i) (i : ι) :
    pi.lift f ≫ pi.π F i = f i := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Map between products -/
@[simps app]
def pi.map (f : ∀ i, F i ⟶ G i) : pi F ⟶ pi G where
  app x i := (f i).app (x i)
  naturality _ _ := by funext; simp

lemma pi.hom_ext {a b : X ⟶ pi F}
    (h : ∀ i, a ≫ pi.π F i = b ≫ pi.π F i) : a = b :=
  Space.hom_ext fun _ x => funext fun i => congrArg (·.app x) (h i)

end Space
end OAI.NumberTheory.Langlands.AG
