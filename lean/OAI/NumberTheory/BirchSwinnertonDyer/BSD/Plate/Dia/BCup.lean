module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdTop

/-!
# Betti cups on diagrams

For diagrams of spaces:
* `D.cupWith E p` (biadditive pairing of coefficients)
* `D.cup E R` (ring coefficients)
* Natural diagrams and coefficients

For diagrams in a category with products and a functor `F` to spaces:
* `D.cupWithAlong E F p`, `D.cupAlong E F R`
* Agree after pull along `D.tensorCmp E F`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable [ProdCat C] [ProdCat C'] [ProdCat C'']

namespace Dia

open Sing

variable {k l : ℤ}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

section

variable {D D' E E' : Dia TopCat.{0}}

@[instance_reducible] def cupWith (D E : Dia TopCat.{0}) (p : M →+ N →+ L) :
    DG.Pair (D.B M) (E.B N) ((D.tensor E).B L) :=
  (tCupWith p).ev D E

lemma tensorDeg_cupWith (f : D.Hom D' k) (g : E.Hom E' l)
    (p : M →+ N →+ L) (x y) :
    (f.tensorDeg g).B L (D'.cupWith E' p x y) =
      D.cupWith E p (f.B M ((D'.B M).par l x)) (g.B N y) :=
  (tCupWith p).ev_tensorDeg f g x y

lemma tensor_cupWith (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (p : M →+ N →+ L) (x y) :
    (f.tensor g).B L (D'.cupWith E' p x y) =
      D.cupWith E p (f.B M x) (g.B N y) :=
  (tCupWith p).ev_tensor f g x y

lemma tensorLeft_cupWith (D : Dia TopCat.{0}) (g : E.Hom E' l)
    (p : M →+ N →+ L) (x y) :
    (g.tensorLeft D).B L (D.cupWith E' p x y) =
      D.cupWith E p ((D.B M).par l x) (g.B N y) :=
  (tCupWith p).ev_tensorLeft D g x y

lemma tensorRight_cupWith (f : D.Hom D' k) (E : Dia TopCat.{0})
    (p : M →+ N →+ L) (x y) :
    (f.tensorRight E).B L (D'.cupWith E p x y) =
      D.cupWith E p (f.B M x) y :=
  (tCupWith p).ev_tensorRight f E x y

lemma cupWith_bilinear (D E : Dia TopCat.{0})
    (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (D.cupWith E p).Bilinear R :=
  (tCupWith_bilinear p R hl hr).ev D E

lemma coeff_cupWith (D E : Dia TopCat.{0})
    (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (x y) :
    (D.tensor E).coeff w (D.cupWith E p x y) =
      D.cupWith E p' (D.coeff u x) (E.coeff v y) :=
  (tCupWith_coeff p p' u v w h).ev D E x y

@[instance_reducible] def cup (D E : Dia TopCat.{0}) (R : Type) [CommRing R] :
    DG.Pair (D.B R) (E.B R) ((D.tensor E).B R) :=
  (tCup R).ev D E

lemma tensorDeg_cup (f : D.Hom D' k) (g : E.Hom E' l)
    (R : Type) [CommRing R] (x y) :
    (f.tensorDeg g).B R (D'.cup E' R x y) =
      D.cup E R (f.B R ((D'.B R).par l x)) (g.B R y) :=
  (tCup R).ev_tensorDeg f g x y

lemma tensor_cup (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (R : Type) [CommRing R] (x y) :
    (f.tensor g).B R (D'.cup E' R x y) =
      D.cup E R (f.B R x) (g.B R y) :=
  (tCup R).ev_tensor f g x y

lemma tensorLeft_cup (D : Dia TopCat.{0}) (g : E.Hom E' l)
    (R : Type) [CommRing R] (x y) :
    (g.tensorLeft D).B R (D.cup E' R x y) =
      D.cup E R ((D.B R).par l x) (g.B R y) :=
  (tCup R).ev_tensorLeft D g x y

lemma tensorRight_cup (f : D.Hom D' k) (E : Dia TopCat.{0})
    (R : Type) [CommRing R] (x y) :
    (f.tensorRight E).B R (D'.cup E R x y) =
      D.cup E R (f.B R x) y :=
  (tCup R).ev_tensorRight f E x y

lemma cup_eq (D E : Dia TopCat.{0}) (R : Type) [CommRing R] :
    D.cup E R = D.cupWith E .mul := rfl

lemma cup_bilinear (D E : Dia TopCat.{0}) (R : Type) [CommRing R] :
    (D.cup E R).Bilinear R :=
  (tCup_bilinear R).ev D E

@[simp] lemma cup_smul_left (D E : Dia TopCat.{0}) (r : R) (x y) :
    D.cup E R (r • x) y = r • D.cup E R x y :=
  (D.cup_bilinear E R).smul_left ..

@[simp] lemma cup_smul_right (D E : Dia TopCat.{0}) (r : R) (x y) :
    D.cup E R x (r • y) = r • D.cup E R x y :=
  (D.cup_bilinear E R).smul_right ..

lemma extB_cup (D E : Dia TopCat.{0}) (σ : R →+* R') (x y) :
    (D.tensor E).extB σ (D.cup E R x y) =
      D.cup E R' (D.extB σ x) (E.extB σ y) :=
  (tCup_coeff σ).ev D E x y

lemma cupWith_of (X Y : TopCat.{0}) (p : M →+ N →+ L) (x y) :
    (of X).cupWith (of Y) p x y =
      (ofProd X Y).hom.B L (bOuterWith X Y p x y) :=
  (tCupWith p).ev_of X Y x y

lemma cup_of (X Y : TopCat.{0}) (R : Type) [CommRing R] (x y) :
    (of X).cup (of Y) R x y =
      (ofProd X Y).hom.B R (bOuter X Y R x y) :=
  (tCup R).ev_of X Y x y

end

section

variable {D D' E E' : Dia C}

@[instance_reducible] def cupWithAlong (D E : Dia C) (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) :
    DG.Pair ((D.map F).B M) ((E.map F).B N) (((D.tensor E).map F).B L) :=
  ((tCupWith p).pre F).ev D E

lemma tensorDeg_cupWithAlong (f : D.Hom D' k) (g : E.Hom E' l)
    (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    ((f.tensorDeg g).map F).B L (D'.cupWithAlong E' F p x y) =
      D.cupWithAlong E F p ((f.map F).B M (((D'.map F).B M).par l x)) ((g.map F).B N y) :=
  ((tCupWith p).pre F).ev_tensorDeg f g x y

lemma tensor_cupWithAlong (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    ((f.tensor g).map F).B L (D'.cupWithAlong E' F p x y) =
      D.cupWithAlong E F p ((f.map F).B M x) ((g.map F).B N y) :=
  ((tCupWith p).pre F).ev_tensor f g x y

lemma tensorLeft_cupWithAlong (D : Dia C) (g : E.Hom E' l)
    (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    ((g.tensorLeft D).map F).B L (D.cupWithAlong E' F p x y) =
      D.cupWithAlong E F p (((D.map F).B M).par l x) ((g.map F).B N y) :=
  ((tCupWith p).pre F).ev_tensorLeft D g x y

lemma tensorRight_cupWithAlong (f : D.Hom D' k) (E : Dia C)
    (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    ((f.tensorRight E).map F).B L (D'.cupWithAlong E F p x y) =
      D.cupWithAlong E F p ((f.map F).B M x) y :=
  ((tCupWith p).pre F).ev_tensorRight f E x y

lemma cupWithAlong_bilinear (D E : Dia C)
    (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (D.cupWithAlong E F p).Bilinear R :=
  ((tCupWith_bilinear p R hl hr).pre F).ev D E

lemma coeff_cupWithAlong (D E : Dia C)
    (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (x y) :
    ((D.tensor E).map F).coeff w (D.cupWithAlong E F p x y) =
      D.cupWithAlong E F p' ((D.map F).coeff u x) ((E.map F).coeff v y) :=
  ((tCupWith_coeff p p' u v w h).pre F).ev D E x y

@[instance_reducible] def cupAlong (D E : Dia C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] :
    DG.Pair ((D.map F).B R) ((E.map F).B R) (((D.tensor E).map F).B R) :=
  ((tCup R).pre F).ev D E

lemma tensorDeg_cupAlong (f : D.Hom D' k) (g : E.Hom E' l)
    (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    ((f.tensorDeg g).map F).B R (D'.cupAlong E' F R x y) =
      D.cupAlong E F R ((f.map F).B R (((D'.map F).B R).par l x)) ((g.map F).B R y) :=
  ((tCup R).pre F).ev_tensorDeg f g x y

lemma tensor_cupAlong (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    ((f.tensor g).map F).B R (D'.cupAlong E' F R x y) =
      D.cupAlong E F R ((f.map F).B R x) ((g.map F).B R y) :=
  ((tCup R).pre F).ev_tensor f g x y

lemma tensorLeft_cupAlong (D : Dia C) (g : E.Hom E' l)
    (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    ((g.tensorLeft D).map F).B R (D.cupAlong E' F R x y) =
      D.cupAlong E F R (((D.map F).B R).par l x) ((g.map F).B R y) :=
  ((tCup R).pre F).ev_tensorLeft D g x y

lemma tensorRight_cupAlong (f : D.Hom D' k) (E : Dia C)
    (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    ((f.tensorRight E).map F).B R (D'.cupAlong E F R x y) =
      D.cupAlong E F R ((f.map F).B R x) y :=
  ((tCup R).pre F).ev_tensorRight f E x y

lemma cupAlong_eq (D E : Dia C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] :
    D.cupAlong E F R = D.cupWithAlong E F .mul := rfl

lemma cupAlong_bilinear (D E : Dia C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] :
    (D.cupAlong E F R).Bilinear R :=
  ((tCup_bilinear R).pre F).ev D E

@[simp] lemma cupAlong_smul_left (D E : Dia C) (F : C ⥤ TopCat.{0}) (r : R) (x y) :
    D.cupAlong E F R (r • x) y = r • D.cupAlong E F R x y :=
  (D.cupAlong_bilinear E F R).smul_left ..

@[simp] lemma cupAlong_smul_right (D E : Dia C) (F : C ⥤ TopCat.{0}) (r : R) (x y) :
    D.cupAlong E F R x (r • y) = r • D.cupAlong E F R x y :=
  (D.cupAlong_bilinear E F R).smul_right ..

lemma extB_cupAlong (D E : Dia C) (F : C ⥤ TopCat.{0}) (σ : R →+* R') (x y) :
    ((D.tensor E).map F).extB σ (D.cupAlong E F R x y) =
      D.cupAlong E F R' ((D.map F).extB σ x) ((E.map F).extB σ y) :=
  ((tCup_coeff σ).pre F).ev D E x y

lemma cupWithAlong_cmp (D E : Dia C) (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    D.cupWithAlong E F p x y =
      (D.tensorCmp E F).B L ((D.map F).cupWith (E.map F) p x y) :=
  (tCupWith p).ev_pre F D E x y

lemma cupWithAlong_identity (D E : Dia TopCat.{0}) (p : M →+ N →+ L) :
    D.cupWithAlong E (𝟭 _) p = D.cupWith E p := rfl

lemma cupWithAlong_comp (D E : Dia C) (F : C ⥤ C') (G : C' ⥤ TopCat.{0})
    (p : M →+ N →+ L) (x y) :
    D.cupWithAlong E (F ⋙ G) p x y =
      ((D.tensorCmp E F).map G).B L ((D.map F).cupWithAlong (E.map F) G p x y) :=
  ((tCupWith p).pre G).ev_pre F D E x y

lemma nat_cupWithAlong (D E : Dia C) {F G : C ⥤ TopCat.{0}} (η : F ⟶ G)
    (p : M →+ N →+ L) (x y) :
    ((D.tensor E).nat η).B L (D.cupWithAlong E G p x y) =
      D.cupWithAlong E F p ((D.nat η).B M x) ((E.nat η).B N y) :=
  (tCupWith p).ev_nat η D E x y

lemma cupAlong_cmp (D E : Dia C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    D.cupAlong E F R x y =
      (D.tensorCmp E F).B R ((D.map F).cup (E.map F) R x y) :=
  (tCup R).ev_pre F D E x y

lemma cupAlong_identity (D E : Dia TopCat.{0}) (R : Type) [CommRing R] :
    D.cupAlong E (𝟭 _) R = D.cup E R := rfl

lemma cupAlong_comp (D E : Dia C) (F : C ⥤ C') (G : C' ⥤ TopCat.{0})
    (R : Type) [CommRing R] (x y) :
    D.cupAlong E (F ⋙ G) R x y =
      ((D.tensorCmp E F).map G).B R ((D.map F).cupAlong (E.map F) G R x y) :=
  ((tCup R).pre G).ev_pre F D E x y

lemma nat_cupAlong (D E : Dia C) {F G : C ⥤ TopCat.{0}} (η : F ⟶ G)
    (R : Type) [CommRing R] (x y) :
    ((D.tensor E).nat η).B R (D.cupAlong E G R x y) =
      D.cupAlong E F R ((D.nat η).B R x) ((E.nat η).B R y) :=
  (tCup R).ev_nat η D E x y

lemma cupAlong_bOne (D : Dia C) (Y : C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x) :
    D.cupAlong (of Y) F R x (bOne (F.obj Y) R) = ((D.pr₁ Y).map F).B R x :=
  ((tCup R).pre F).ev_unit_right D Y (one (F.obj Y) R) (cycle_one (F.obj Y) R) (by
    intro X f z
    change Sing.cup (F.obj X) R z
      (Sing.pull (F.map f).hom.continuous R (one (F.obj Y) R)) = z
    rw [pull_one, Sing.cup_one]) x

lemma bOne_cupAlong (X : C) (E : Dia C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (y) :
    (of X).cupAlong E F R (bOne (F.obj X) R) y = ((pr₂ X E).map F).B R y :=
  ((tCup R).pre F).ev_unit_left X E (one (F.obj X) R)
    (deg_one (F.obj X) R) (cycle_one (F.obj X) R) (by
      intro Y f z
      change Sing.cup (F.obj Y) R
        (Sing.pull (F.map f).hom.continuous R (one (F.obj X) R)) z = z
      rw [pull_one, one_cup]) y

open ProdCat

lemma cupWithAlong_of (X Y : C) (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    (of X).cupWithAlong (of Y) F p x y =
      ((ofProd X Y).hom.map F).B L
        (bCupWith _ p
          (bPull (F.map (fst X Y)).hom.continuous M x)
          (bPull (F.map (snd X Y)).hom.continuous N y)) := by
  let q := (tCupWith p).pre F
  have h : (q.outer X Y).H = (q.app (X ×ᶜ Y)).H.comp
      (((Sing M).pre F).pull (fst X Y)).H
      (((Sing N).pre F).pull (snd X Y)).H :=
    DG.Pair.H_comp ..
  have s := q.ev_of X Y x y
  rw [h] at s
  exact s

lemma cupAlong_of (X Y : C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    (of X).cupAlong (of Y) F R x y =
      ((ofProd X Y).hom.map F).B R
        (Sing.bCup _ R
          (bPull (F.map (fst X Y)).hom.continuous R x)
          (bPull (F.map (snd X Y)).hom.continuous R y)) :=
  cupWithAlong_of X Y F (.mul : R →+ R →+ R) x y

lemma diag_cupWithAlong (X : C) (F : C ⥤ TopCat.{0}) (p : M →+ N →+ L) (x y) :
    (((ofHom (diag X)) ≫ᵈ (ofProd X X).inv).map F).B L
      ((of X).cupWithAlong (of X) F p x y) =
      bCupWith (F.obj X) p x y := by
  exact ((tCupWith p).pre F).ev_diag X x y

lemma diag_cupAlong (X : C) (F : C ⥤ TopCat.{0}) (R : Type) [CommRing R] (x y) :
    (((ofHom (diag X)) ≫ᵈ (ofProd X X).inv).map F).B R
      ((of X).cupAlong (of X) F R x y) =
      Sing.bCup (F.obj X) R x y :=
  ((tCup R).pre F).ev_diag X x y

end

lemma cup_bOne (D : Dia TopCat.{0}) (Y : TopCat.{0}) (R : Type) [CommRing R] (x) :
    D.cup (of Y) R x (bOne Y R) = (D.pr₁ Y).B R x :=
  cupAlong_bOne D Y (𝟭 _) R x

lemma bOne_cup (X : TopCat.{0}) (E : Dia TopCat.{0}) (R : Type) [CommRing R] (y) :
    (of X).cup E R (bOne X R) y = (pr₂ X E).B R y :=
  bOne_cupAlong X E (𝟭 _) R y

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
