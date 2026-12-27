module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Drum

/-!
# Product of evaluations from a product of theories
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

open Dia ProdCat

namespace Theory.Pair

variable {T T' U U' V V' W : Theory C}
  {R : Type} [CommRing R]
  (p : T.Pair U V)
variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}

/-- External cup. -/
@[instance_reducible] def outer (X Y : C) :
    DG.Pair (T.obj X) (U.obj Y) (V.obj (X ×ᶜ Y)) :=
  (p.app (X ×ᶜ Y)).comp (T.pull (fst X Y)) (U.pull (snd X Y))

lemma outer_apply (X Y : C) (x y) :
    p.outer X Y x y = p.app (X ×ᶜ Y) (T.pull (fst X Y) x) (U.pull (snd X Y) y) := rfl

section

variable {X X' Y Y' Z : C}

lemma pull_outer (u : Z ⟶ X ×ᶜ Y) (x y) :
    V.pull u (p.outer X Y x y) =
      p.app Z (T.pull (u ≫ fst X Y) x) (U.pull (u ≫ snd X Y) y) := by
  simp [outer_apply, p.natural]

lemma pull_fork_outer (f : Z ⟶ X) (g : Z ⟶ Y) (x y) :
    V.pull (fork f g) (p.outer X Y x y) = p.app Z (T.pull f x) (U.pull g y) := by
  simp [pull_outer]

lemma pull_diag_outer (X : C) (x y) :
    V.pull (diag X) (p.outer X X x y) = p.app X x y := by
  simp [pull_outer]

lemma outer_natural (f : X ⟶ X') (g : Y ⟶ Y') (x y) :
    V.pull (pm f g) (p.outer X' Y' x y) = p.outer X Y (T.pull f x) (U.pull g y) := by
  rw [pull_outer]
  simp [outer_apply]

lemma outer_pre (F : C' ⥤ C) (X Y) (x y) :
    (p.pre F).outer X Y x y =
      V.pull (cmp F X Y) (p.outer (F.obj X) (F.obj Y) x y) := by
  rw [pull_outer, cmp_fst, cmp_snd]
  rfl

end

@[instance_reducible] def bipair : Bipair T U (V.pre (product C)) where
  app := p.outer
  natural f g x y := p.outer_natural f g x y

/-- Product of evaluations. -/
@[instance_reducible] def eval (D E : Dia C) :
    DG.Pair (D.eval T) (E.eval U) ((D.tensor E).eval V) :=
  p.bipair.eval D E

lemma get_eval (D E : Dia C) (x y) (i) :
    (D.tensor E).get V (p.eval D E x y) i =
      p.outer (D.X i.1) (E.X i.2)
        ((T.obj _).par (E.deg i.2) (D.get T x i.1)) (E.get U y i.2) := rfl

@[instance_reducible] def ev (D E : Dia C) :
    DG.Pair (D.ev T) (E.ev U) ((D.tensor E).ev V) :=
  (p.eval D E).H

@[simp] lemma ev_cl (D E : Dia C) (x hx y hy) :
    p.ev D E ((D.eval T).cl x hx) ((E.eval U).cl y hy) =
      ((D.tensor E).eval V).cl (p.eval D E x y) ((p.eval D E).cycle hx hy) :=
  DG.Pair.H_cl ..

lemma pull_eval (D D' E E' : Dia C) (a : DMat D.X D'.X) {b : DMat E.X E'.X}
    (hb : b.Deg E.deg E'.deg l) (x y) :
    (D.tensor E).pull (D'.tensor E') V (DMat.tensor D'.deg l a b) (p.eval D' E' x y) =
      p.eval D E (D.pull D' T a ((D'.eval T).par l x)) (E.pull E' U b y) :=
  p.bipair.pull_eval D D' E E' a hb x y

lemma eval_tensorDeg (f : D.Hom D' k) (g : E.Hom E' l) (x y) :
    (f.tensorDeg g).eval V (p.eval D' E' x y) =
      p.eval D E (f.eval T ((D'.eval T).par l x)) (g.eval U y) :=
  p.pull_eval D D' E E' f.mat g.deg x y

lemma eval_tensor (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (x y) :
    (f.tensor g).eval V (p.eval D' E' x y) =
      p.eval D E (f.eval T x) (g.eval U y) :=
  p.eval_tensorDeg f g x y

lemma eval_tensorLeft (D : Dia C) (g : E.Hom E' l) (x y) :
    (g.tensorLeft D).eval V (p.eval D E' x y) =
      p.eval D E ((D.eval T).par l x) (g.eval U y) := by
  simp [Dia.Hom.tensorLeft, eval_tensorDeg]

lemma eval_tensorRight (f : D.Hom D' k) (E : Dia C) (x y) :
    (f.tensorRight E).eval V (p.eval D' E x y) =
      p.eval D E (f.eval T x) y := by
  simp [Dia.Hom.tensorRight, eval_tensorDeg]

lemma ev_tensorDeg (f : D.Hom D' k) (g : E.Hom E' l) (x y) :
    (f.tensorDeg g).ev V (p.ev D' E' x y) =
      p.ev D E (f.ev T ((D'.ev T).par l x)) (g.ev U y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp [eval_tensorDeg]

lemma ev_tensor (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (x y) :
    (f.tensor g).ev V (p.ev D' E' x y) =
      p.ev D E (f.ev T x) (g.ev U y) :=
  p.ev_tensorDeg f g x y

lemma ev_tensorLeft (D : Dia C) (g : E.Hom E' l) (x y) :
    (g.tensorLeft D).ev V (p.ev D E' x y) =
      p.ev D E ((D.ev T).par l x) (g.ev U y) := by
  simp [Dia.Hom.tensorLeft, ev_tensorDeg]

lemma ev_tensorRight (f : D.Hom D' k) (E : Dia C) (x y) :
    (f.tensorRight E).ev V (p.ev D' E x y) =
      p.ev D E (f.ev T x) y := by
  simp [Dia.Hom.tensorRight, ev_tensorDeg]

lemma eval_pre (F : C' ⥤ C) (D E : Dia C') (x y) :
    (p.pre F).eval D E x y =
      (D.tensorCmp E F).eval V (p.eval (D.map F) (E.map F) x y) :=
  eval_ext fun i => p.outer_pre F (D.X i.1) (E.X i.2)
    ((T.obj _).par (E.deg i.2) (D.get (T.pre F) x i.1)) (E.get (U.pre F) y i.2)

lemma ev_pre (F : C' ⥤ C) (D E : Dia C') (x y) :
    (p.pre F).ev D E x y =
      (D.tensorCmp E F).ev V (p.ev (D.map F) (E.map F) x y) :=
  DG.Pair.H_post_eq ((p.pre F).eval D E) (p.eval (D.map F) (E.map F))
    ((D.tensorCmp E F).eval V) (p.eval_pre F D E) x y

namespace Bilinear

variable [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
  [T.Linear R] [U.Linear R]
  {p}

lemma outer (h : p.Bilinear R) (X Y) :
    (p.outer X Y).Bilinear R :=
  (h _).comp (T.pull_linear R (fst X Y)) (U.pull_linear R (snd X Y))

lemma bipair (h : p.Bilinear R) : p.bipair.Bilinear R :=
  h.outer

lemma eval (h : p.Bilinear R) (D E : Dia C) :
    (p.eval D E).Bilinear R :=
  h.bipair.eval D E

lemma ev [V.Linear R] (h : p.Bilinear R) (D E : Dia C) :
    (p.ev D E).Bilinear R :=
  (h.eval D E).H

end Bilinear

namespace CommSq

variable {p} {q : T'.Pair U' V'} {α : T.Hom T'} {β : U.Hom U'} {γ : V.Hom V'}

lemma outer (h : p.CommSq q α β γ) (X Y : C) (x y) :
    γ.app _ (p.outer X Y x y) = q.outer X Y (α.app X x) (β.app Y y) := by
  simp [Pair.outer_apply, h (X ×ᶜ Y), α.natural, β.natural]

lemma bipair (h : p.CommSq q α β γ) :
    p.bipair.CommSq q.bipair α β (γ.pre (product C)) :=
  h.outer

lemma eval (h : p.CommSq q α β γ) (D E : Dia C) (x y) :
    γ.eval (D.tensor E) (p.eval D E x y) =
      q.eval D E (α.eval D x) (β.eval E y) :=
  h.bipair.eval D E x y

lemma ev (h : p.CommSq q α β γ) (D E : Dia C) (x y) :
    γ.ev (D.tensor E) (p.ev D E x y) =
      q.ev D E (α.ev D x) (β.ev E y) :=
  h.bipair.ev D E x y

end CommSq

omit [ProdCat C] in
lemma eval_nat {F G : C' ⥤ C} (η : F ⟶ G) (D E : Dia C') (x y) :
    ((D.tensor E).nat η).eval V ((p.pre G).eval D E x y) =
      (p.pre F).eval D E ((D.nat η).eval T x) ((E.nat η).eval U y) :=
  (p.commSq_nat η).eval D E x y

lemma eval_of (X Y : C) (x y) :
    p.eval (of X) (of Y) x y =
      (ofProd X Y).hom.eval V (p.outer X Y x y) :=
  p.bipair.eval_of X Y x y

omit [ProdCat C] in
lemma ev_nat {F G : C' ⥤ C} (η : F ⟶ G) (D E : Dia C') (x y) :
    ((D.tensor E).nat η).ev V ((p.pre G).ev D E x y) =
      (p.pre F).ev D E ((D.nat η).ev T x) ((E.nat η).ev U y) :=
  (p.commSq_nat η).ev D E x y

lemma ev_of (X Y : C) (x y) :
    p.ev (of X) (of Y) x y =
      (ofProd X Y).hom.ev V ((p.outer X Y).H x y) :=
  p.bipair.ev_of X Y x y

@[instance_reducible] def outerDrum (X : C) :
    Drum (T.obj X) U (V.pre (left X)) :=
  p.bipair.drum X

lemma outerDrum_app (X Y : C) : (p.outerDrum X).app Y = p.outer X Y := rfl

lemma eval_of_left (X : C) (E : Dia C) (x y) :
    p.eval (of X) E x y =
      (ofTensor X E).hom.eval V ((p.outerDrum X).eval E x y) :=
  p.bipair.eval_of_left X E x y

lemma ev_of_left (X : C) (E : Dia C) (x y) :
    p.ev (of X) E x y =
      (ofTensor X E).hom.ev V ((p.outerDrum X).ev E x y) :=
  p.bipair.ev_of_left X E x y

lemma eval_at_left (X : C) (α : U.Hom (V.pre (left X)) k)
    (E : Dia C) (x) (hx : (T.obj X).Deg k x)
    (h : ∀ j y, p.outer X (E.X j) x y = α.app _ y) (y) :
    p.eval (of X) E x y =
      (ofTensor X E).hom.eval V (α.eval E y) := by
  rw [eval_of_left]
  exact congrArg _ ((p.outerDrum X).eval_at_left α E x hx h y)

lemma eval_at_right (Y : C) (α : T.Hom (V.pre (right Y)))
    (D : Dia C) (y : U.obj Y)
    (h : ∀ i x, p.outer (D.X i) Y x y = α.app _ x) (x) :
    p.eval D (of Y) x y =
      (D.tensorOf Y).hom.eval V (α.eval D x) :=
  p.bipair.eval_at_right Y α D y h x

lemma ev_at_left (X : C) (α : U.Hom (V.pre (left X)) k)
    (E : Dia C) (x) (hx : (T.obj X).Deg k x) (cx : (T.obj X).Cycle x)
    (h : ∀ j y, p.outer X (E.X j) x y = α.app _ y) (y) :
    p.ev (of X) E ((T.obj X).cl x cx) y =
      (ofTensor X E).hom.ev V (α.ev E y) := by
  rw [ev_of_left]
  exact congrArg _ ((p.outerDrum X).ev_at_left α E x hx cx h y)

lemma ev_at_right (Y : C) (α : T.Hom (V.pre (right Y)))
    (D : Dia C) (y : U.obj Y) (cy : (U.obj Y).Cycle y)
    (h : ∀ i x, p.outer (D.X i) Y x y = α.app _ x) (x) :
    p.ev D (of Y) x ((U.obj Y).cl y cy) =
      (D.tensorOf Y).hom.ev V (α.ev D x) :=
  p.bipair.ev_at_right Y α D y cy h x

lemma eval_unit_right (p : T.Pair U T) (D : Dia C) (Y : C) (e : U.obj Y)
    (h : ∀ X (f : X ⟶ Y) x, p.app X x (U.pull f e) = x) (x) :
    p.eval D (of Y) x e = (D.pr₁ Y).eval T x := by
  refine eval_ext fun i => ?_
  exact h _ _ _

lemma eval_unit_left (p : T.Pair U U) (X : C) (E : Dia C) (e : T.obj X)
    (de : (T.obj X).Deg 0 e) (h : ∀ Y (f : Y ⟶ X) y, p.app Y (T.pull f e) y = y) (y) :
    p.eval (of X) E e y = (pr₂ X E).eval U y := by
  refine eval_ext fun i => ?_
  rw [get_eval, outer_apply, get_of]
  change p.app _ (T.pull _ ((T.obj X).par _ e)) _ = _
  rw [de.par, mul_zero, tw_zero_apply, h]
  rfl

lemma ev_unit_right (p : T.Pair U T) (D : Dia C) (Y : C) (e : U.obj Y)
    (ce : (U.obj Y).Cycle e)
    (h : ∀ X (f : X ⟶ Y) x, p.app X x (U.pull f e) = x) (x) :
    p.ev D (of Y) x ((U.obj Y).cl e ce) = (D.pr₁ Y).ev T x := by
  change p.ev _ _ _ (((of Y).eval U).cl e ce) = _
  induction x using DG.H_induction
  simp [eval_unit_right p D Y e h]

lemma ev_unit_left (p : T.Pair U U) (X : C) (E : Dia C) (e : T.obj X)
    (de : (T.obj X).Deg 0 e) (ce : (T.obj X).Cycle e)
    (h : ∀ Y (f : Y ⟶ X) y, p.app Y (T.pull f e) y = y) (y) :
    p.ev (of X) E ((T.obj X).cl e ce) y = (pr₂ X E).ev U y := by
  change p.ev _ _ (((of X).eval T).cl e ce) _ = _
  induction y using DG.H_induction
  simp [eval_unit_left p X E e de h]
/-- External product restricted to the diagonal. -/
lemma eval_diag (X : C) (x y) :
    ((ofHom (diag X)) ≫ᵈ (ofProd X X).inv).eval V
      (p.eval (of X) (of X) x y) =
      p.app X x y := by
  rw [eval_of, Dia.Hom.eval_post, DG.Hom.composeRight_apply, Iso.eval_inv_hom]
  exact p.pull_diag_outer X x y

lemma ev_diag (X : C) (x y) :
    ((ofHom (diag X)) ≫ᵈ (ofProd X X).inv).ev V
      (p.ev (of X) (of X) x y) =
      (p.app X).H x y :=
  (DG.Pair.H_post_eq (p.app X) (p.eval (of X) (of X))
    (((ofHom (diag X)) ≫ᵈ (ofProd X X).inv).eval V)
    (fun x y => (p.eval_diag X x y).symm) x y).symm


end Theory.Pair
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
