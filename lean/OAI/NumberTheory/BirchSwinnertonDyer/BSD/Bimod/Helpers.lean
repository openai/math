module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod.Map

/-! Helpers for commuting squares and morphisms of bimodules. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Bimod

section
variable {C : Type*} [Category C] [Preadditive C] (B : Bimod C)
variable {X Y Z W X' Y' Z' W' : C}

theorem square_id_iff {a b : B.Hom X Y} :
    B.Square a b (𝟙 _) (𝟙 _) ↔ a = b := by simp [Square]

theorem Square.inv' {B : Bimod C}
    {a : B.Hom X Y} {b : B.Hom X' Y'} {f : X ≅ X'} {g : Y ≅ Y'}
    (h : B.Square a b f.hom g.hom) :
    B.Square b a f.inv g.inv := by simpa using h.inv

theorem Square.precomp {B : Bimod C}
    {a : B.Hom X Y} {b : B.Hom X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {q : Z ⟶ X} {r : Z' ⟶ X'} {e : Z ⟶ Z'}
    (h : B.Square a b f g) (hf : q ≫ f = e ≫ r) :
    B.Square (B.pre q a) (B.pre r b) e g := by
  rw [Square, pre_post, h, ← comp_pre, hf, comp_pre]

theorem Square.postcomp {B : Bimod C}
    {a : B.Hom X Y} {b : B.Hom X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {q : Y ⟶ Z} {r : Y' ⟶ Z'} {e : Z ⟶ Z'}
    (h : B.Square a b f g) (hg : q ≫ e = g ≫ r) :
    B.Square (B.post a q) (B.post b r) f e := by
  rw [Square, post_post, hg, h.post]

theorem square_sandwich {a : B.Hom X Y} {b : B.Hom X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {p : W ⟶ X} {p' : W' ⟶ X'}
    {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {d : W ⟶ W'} {e : Z ⟶ Z'}
    (hf : p ≫ f = d ≫ p') (hg : q ≫ e = g ≫ q') (h : B.Square a b f g) :
    B.Square (B.post (B.pre p a) q) (B.post (B.pre p' b) q') d e :=
  (h.precomp hf).postcomp hg

/-- Move an edge along isomorphisms on the endpoints. -/
def relabel (e : X ≅ X') (e' : Y ≅ Y') : B.Hom X Y →+ B.Hom X' Y' :=
  (B.preLeft e.inv Y').comp (B.postRight X e'.hom)

theorem square_relabel (e : X ≅ X') (e' : Y ≅ Y') (a : B.Hom X Y) :
    B.Square a (B.relabel e e' a) e.hom e'.hom := by
  change _ = B.pre _ (B.pre _ _)
  rw [← comp_pre, Iso.hom_inv_id, id_pre]
  rfl

theorem relabel_pre (e : X ≅ X') (e' : Y ≅ Y') (e'' : Z ≅ Z')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f ≫ e'.hom = e.hom ≫ g) (a : B.Hom Y Z) :
    B.relabel e e'' (B.pre f a) = B.pre g (B.relabel e' e'' a) :=
  (B.square_relabel e e'' _).unique_target ((B.square_relabel e' e'' a).precomp hf)

theorem relabel_post (e : X ≅ X') (e' : Y ≅ Y') (e'' : Z ≅ Z')
    {f : Y ⟶ Z} {g : Y' ⟶ Z'} (hf : f ≫ e''.hom = e'.hom ≫ g) (a : B.Hom X Y) :
    B.relabel e e'' (B.post a f) = B.post (B.relabel e e' a) g :=
  (B.square_relabel e e'' _).unique_target ((B.square_relabel e e' a).postcomp hf)

section
variable {U V W : B.Delta}

theorem id_fst (U : B.Delta) : Prod.fst (𝟙 U) = 𝟙 _ := rfl
theorem id_snd (U : B.Delta) : Prod.snd (𝟙 U) = 0 := rfl

theorem comp_fst (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl
theorem comp_snd (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).2 = B.post f.2 g.1 + B.pre f.1 g.2 := rfl

theorem inc_fst (f : X ⟶ Y) : (B.inc.map f).1 = f := rfl
theorem inc_snd (f : X ⟶ Y) : (B.inc.map f).2 = 0 := rfl

end

attribute [local simp] id_fst id_snd comp_fst comp_snd inc_fst inc_snd

/-- An action becomes an automorphism in the square-zero extension. -/
def aut (a : B.Hom X X) : B.inc.obj X ≅ B.inc.obj X where
  hom := (𝟙 _, a)
  inv := (𝟙 _, -a)
  hom_inv_id := Prod.ext (Category.id_comp _) (by simp)
  inv_hom_id := Prod.ext (Category.id_comp _) (by simp)

@[simp] theorem aut_hom_fst (a : B.Hom X X) : (B.aut a).hom.1 = 𝟙 _ := rfl
@[simp] theorem aut_hom_snd (a : B.Hom X X) : (B.aut a).hom.2 = a := rfl

theorem equivar_iff_aut (a : B.Hom X X) (b : B.Hom Y Y) (f : X ⟶ Y) :
    B.Equivar f a b ↔ (B.aut a).hom ≫ B.inc.map f = B.inc.map f ≫ (B.aut b).hom := by
  rw [Prod.ext_iff]
  simp [Equivar, Square]

theorem equivar_snd {a : B.inc.obj X ⟶ B.inc.obj X} {b : B.inc.obj Y ⟶ B.inc.obj Y}
    {f : X ⟶ Y} (h : a ≫ B.inc.map f = B.inc.map f ≫ b) :
    B.Equivar f a.2 b.2 := by
  simpa [Equivar,Square] using congrArg Prod.snd h

end

end BSD.Bimod

end OAI.NumberTheory.BirchSwinnertonDyer
