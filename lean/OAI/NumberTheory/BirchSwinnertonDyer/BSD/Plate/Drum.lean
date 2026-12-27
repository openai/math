module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bipair

/-!
# Pairings with a constant left factor

A `Drum` lets a DG object act on a theory; it evaluates on a diagram with a sign.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

structure Drum (A : DG) (T U : Theory C) where
  app : ∀ X, A.Pair (T.obj X) (U.obj X)
  natural {X Y} (f : X ⟶ Y) (x) (y) :
    U.pull f (app Y x y) = app X x (T.pull f y)

open Dia

namespace Drum

variable {A A' : DG} {T T' U U' V : Theory C}
  {R : Type} [CommRing R]
  (w : Drum A T U)
variable {D E K L : Dia C} {k l m n : ℤ}

@[ext] lemma ext {w u : Drum A T U} (h : ∀ X x y, w.app X x y = u.app X x y) :
    w = u := by
  have e : w.app = u.app := funext fun _ => DG.Pair.ext (h _)
  cases w; cases u
  congr

def Bilinear (w : Drum A T U) (R : Type) [CommRing R]
    [Module R A] [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] : Prop :=
  ∀ X, (w.app X).Bilinear R

def CommSq (w : Drum A T U) (u : Drum A' T' U')
    (f : A.Hom A') (α : T.Hom T') (β : U.Hom U') : Prop :=
  ∀ X x y, β.app X (w.app X x y) = u.app X (f x) (α.app X y)

@[instance_reducible] def fastPar (A : DG) (k : ℤ) (x : A) : A :=
  match k with
  | .ofNat .zero => x
  | .ofNat (.succ _) | .negSucc _ => A.par k x

lemma fastPar_eq (A : DG) (k : ℤ) (x) : fastPar A k x = A.par k x := by
  cases k with
  | ofNat n => cases n <;> rfl
  | negSucc => rfl

section

variable (D E)

@[instance_reducible] def evalFn (x : A) (y : D.eval T) : D.eval U :=
  D.pack U fun i => w.app (D.X i) (fastPar A (D.deg i) x) (D.get T y i)

lemma get_evalFn (x y) (i) :
    D.get U (w.evalFn D x y) i = w.app (D.X i) (A.par (D.deg i) x) (D.get T y i) := by
  simp [evalFn, fastPar_eq]

lemma d_evalFn (x y) :
    (D.eval U).d (w.evalFn D x y) =
      w.evalFn D (A.d x) y + w.evalFn D (A.odd x) ((D.eval T).d y) := by
  refine eval_ext fun i => ?_
  simp [get_d, get_evalFn, Word.map_run, DG.odd_par, w.natural]
  rw [← add_assoc]
  congr 1
  refine (D.δ_deg' i).congr fun a ha => ?_
  rw [ha, DG.par_add, DG.par_one, DG.odd_odd]

/-- Evaluate a pairing with a constant left factor. -/
@[instance_reducible] def eval : A.Pair (D.eval T) (D.eval U) :=
  .quick (w.evalFn D)
    (fun _ _ _ => eval_ext fun _ => by simp [get_evalFn])
    (fun _ _ _ => eval_ext fun _ => by simp [get_evalFn])
    (by
      intro k l x y hx hy
      rw [eval_deg_iff] at hy ⊢
      intro i
      rw [get_evalFn, add_sub_assoc]
      exact (w.app _).deg (DG.deg_par.mpr hx) (hy i))
    (w.d_evalFn D)

@[simp] lemma get_eval (x y) (i) :
    D.get U (w.eval D x y) i = w.app (D.X i) (A.par (D.deg i) x) (D.get T y i) :=
  w.get_evalFn D x y i

lemma eval_of (X : C) : w.eval (of X) = w.app X := by
  with_reducible_and_instances rfl

lemma pull_eval {a : DMat D.X E.X} (ha : a.Deg D.deg E.deg k) (x y) :
    D.pull E U a (w.eval E x y) = w.eval D (A.par k x) (D.pull E T a y) := by
  refine eval_ext fun i => ?_
  rw [get_pull, get_eval, get_pull, Word.map_run]
  refine (ha i).congr fun b hb => ?_
  rw [get_eval, w.natural, hb, DG.par_add, DG.par_par]

@[instance_reducible] def ev : A.H.Pair (D.ev T) (D.ev U) :=
  (w.eval D).H

@[simp] lemma ev_cl (x hx y hy) :
    w.ev D (A.cl x hx) ((D.eval T).cl y hy) =
      (D.eval U).cl (w.eval D x y) ((w.eval D).cycle hx hy) :=
  DG.Pair.H_cl ..

lemma ev_of (X : C) : w.ev (of X) = (w.app X).H := rfl

end

lemma eval_natural_par (f : D.Hom E k) (x y) :
    f.eval U (w.eval E x y) = w.eval D (A.par k x) (f.eval T y) :=
  w.pull_eval D E f.deg x y

lemma eval_natural (f : D ⟶ᵈ E) (x y) :
    f.eval U (w.eval E x y) = w.eval D x (f.eval T y) :=
  w.eval_natural_par ..

lemma ev_natural_par (f : D.Hom E k) (x y) :
    f.ev U (w.ev E x y) = w.ev D (A.H.par k x) (f.ev T y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp [eval_natural_par]

lemma ev_natural (f : D ⟶ᵈ E) (x y) :
    f.ev U (w.ev E x y) = w.ev D x (f.ev T y) :=
  w.ev_natural_par ..

lemma eval_congr (u : Drum A T U) (D : Dia C)
    (h : ∀ i x y, w.app (D.X i) x y = u.app (D.X i) x y) :
    w.eval D = u.eval D :=
  DG.Pair.ext fun _ _ => eval_ext fun _ => by simp [h]

@[instance_reducible] def pre (F : C' ⥤ C) : Drum A (T.pre F) (U.pre F) where
  app X := w.app (F.obj X)
  natural f x y := w.natural (F.map f) x y

lemma pre_app (F : C' ⥤ C) (X) : (w.pre F).app X = w.app (F.obj X) := rfl

lemma eval_pre (F : C' ⥤ C) (D : Dia C') :
    (w.pre F).eval D = w.eval (D.map F) := rfl

lemma ev_pre (F : C' ⥤ C) (D : Dia C') :
    (w.pre F).ev D = w.ev (D.map F) := rfl

section Linear

variable [Module R A] [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]

lemma Bilinear.pre {w : Drum A T U} (h : w.Bilinear R) (F : C' ⥤ C) :
    (w.pre F).Bilinear R :=
  fun _ => h _

variable [A.Linear R]

lemma eval_bilinear (D : Dia C) (h : ∀ i, (w.app (D.X i)).Bilinear R) :
    (w.eval D).Bilinear R where
  smul_left _ _ _ := eval_ext fun i => by simp [(h i).smul_left]
  smul_right _ _ _ := eval_ext fun i => by simp [(h i).smul_right]

lemma Bilinear.eval {w : Drum A T U} (h : w.Bilinear R) (D : Dia C) :
    (w.eval D).Bilinear R :=
  w.eval_bilinear D fun _ => h _

lemma Bilinear.ev [T.Linear R] [U.Linear R]
    {w : Drum A T U} (h : w.Bilinear R) (D : Dia C) :
    (w.ev D).Bilinear R :=
  (h.eval D).H

end Linear

lemma eval_deg_sq (u : Drum A' T' U')
    (f : A.Hom A' k) (α : T.Hom T' l) (β : U.Hom U' n)
    (hdeg : n = k+l) (D : Dia C)
    (h : ∀ i x y, β.app _ (w.app (D.X i) x y) =
      u.app _ (f (A.par l x)) (α.app _ y)) (x y) :
    β.eval D (w.eval D x y) = u.eval D (f (A.par l x)) (α.eval D y) := by
  subst n
  refine eval_ext fun i => ?_
  simp [h, add_mul, tw_add_apply]
  rw [DG.par_comm, mul_comm k, tw_comm]

namespace CommSq

variable {w} {u : Drum A' T' U'} {f : A.Hom A'} {α : T.Hom T'} {β : U.Hom U'}

lemma eval (h : w.CommSq u f α β) (D : Dia C) (x y) :
    β.eval D (w.eval D x y) = u.eval D (f x) (α.eval D y) :=
  w.eval_deg_sq u f α β rfl D (fun _ x y => h _ x y) x y

lemma ev (h : w.CommSq u f α β) (D : Dia C) (x y) :
    β.ev D (w.ev D x y) = u.ev D (f.H x) (α.ev D y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp [h.eval]

end CommSq

lemma eval_assoc {B : DG} (p : A.Pair B A')
    (u : Drum A' T V) (s : Drum A U V) (t : Drum B T U)
    (D : Dia C)
    (h : ∀ i x y z, u.app (D.X i) (p x y) z = s.app _ x (t.app _ y z)) (x y z) :
    u.eval D (p x y) z = s.eval D x (t.eval D y z) :=
  eval_ext fun _ => by simp [h]

lemma ev_assoc {B : DG} (p : A.Pair B A')
    (u : Drum A' T V) (s : Drum A U V) (t : Drum B T U)
    (D : Dia C)
    (h : ∀ i x y z, u.app (D.X i) (p x y) z = s.app _ x (t.app _ y z)) (x y z) :
    u.ev D (p.H x y) z = s.ev D x (t.ev D y z) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  induction z using DG.H_induction
  simp [eval_assoc p u s t D h]

/-- Comparison after plugging in a homogeneous element on the left. -/
lemma eval_at_left (α : T.Hom U k) (D : Dia C) (x) (hx : A.Deg k x)
    (h : ∀ i y, w.app (D.X i) x y = α.app _ y) (y) :
    w.eval D x y = α.eval D y :=
  eval_ext fun _ => by simp [hx.par, h, mul_comm]

lemma ev_at_left (α : T.Hom U k) (D : Dia C) (x) (hx : A.Deg k x) (cx : A.Cycle x)
    (h : ∀ i y, w.app (D.X i) x y = α.app _ y) (y) :
    w.ev D (A.cl x cx) y = α.ev D y := by
  induction y using DG.H_induction
  simp [eval_at_left w α D x hx h]

@[instance_reducible] def left (x) (hx : A.Deg k x) (cx : A.Cycle x) : T.Hom U k where
  app X := (w.app X).left x hx cx
  natural f y := (w.natural f x y).symm

lemma eval_left (x) (hx : A.Deg k x) (cx : A.Cycle x) (D : Dia C) (y) :
    (w.left x hx cx).eval D y = w.eval D x y :=
  (w.eval_at_left _ D x hx (fun _ _ => rfl) y).symm

lemma ev_left (x) (hx : A.Deg k x) (cx : A.Cycle x) (D : Dia C) (y) :
    (w.left x hx cx).ev D y = w.ev D (A.cl x cx) y :=
  (w.ev_at_left _ D x hx cx (fun _ _ => rfl) y).symm

end Drum

namespace DG.Pair

lemma H_post_eq {A B C C' : DG} (p : A.Pair B C) (q : A.Pair B C') (f : C'.Hom C)
    (h : ∀ x y, p x y = f (q x y)) (x y) : p.H x y = f.H (q.H x y) := by
  induction x using DG.H_induction
  induction y using DG.H_induction
  simp [h]

lemma H_at_right {A B C D : DG} (p : A.Pair B C)
    (α : A.Hom D) (β : D.Hom C)
    (y) (cy : B.Cycle y)
    (h : ∀ x, p x y = β (α x)) (x) :
    p.H x (B.cl y cy) = β.H (α.H x) := by
  induction x using DG.H_induction
  simp [h]

end DG.Pair

namespace Bipair

variable {T T' : Theory C} {U U' : Theory C'} {V V' : Theory (C × C')}
  {R : Type} [CommRing R]
variable (p : Bipair T U V)
variable {D D' D'' : Dia C} {E E' E'' : Dia C'} {k l n k' l' : ℤ}

@[instance_reducible] def drum (X : C) :
    Drum (T.obj X) U (V.pre (BoxCat.left X C')) where
  app Y := p.app X Y
  natural f x y := by simpa using! p.natural (𝟙 X) f x y

lemma drum_app (X Y) : (p.drum X).app Y = p.app X Y := rfl

lemma Bilinear.drum [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
    {p : Bipair T U V} (h : p.Bilinear R) (X : C) :
    (p.drum X).Bilinear R :=
  fun Y => h X Y

lemma eval_of_left (X : C) (E : Dia C') (x y) :
    p.eval (of X) E x y =
      (ofBox X E).hom.eval V ((p.drum X).eval E x y) := by
  refine eval_ext fun i => ?_
  let z := (p.drum X).eval E x y
  change _ = V.pull (𝟙 (X,E.X i.2)) (E.get (V.pre (BoxCat.left X C')) z i.2)
  rw [V.pull_id]
  exact ((p.drum X).get_eval E x y i.2).symm

lemma ev_of_left (X : C) (E : Dia C') (x y) :
    p.ev (of X) E x y =
      (ofBox X E).hom.ev V ((p.drum X).ev E x y) :=
  DG.Pair.H_post_eq (p.eval (of X) E) ((p.drum X).eval E)
    ((ofBox X E).hom.eval V) (p.eval_of_left X E) x y

lemma eval_of (X : C) (Y : C') (x y) :
    p.eval (of X) (of Y) x y =
      ((of X).boxOf Y).hom.eval V (p.app X Y x y) :=
  p.eval_of_left X (of Y) x y

lemma ev_of (X : C) (Y : C') (x y) :
    p.ev (of X) (of Y) x y =
      ((of X).boxOf Y).hom.ev V ((p.app X Y).H x y) :=
  p.ev_of_left X (of Y) x y

lemma eval_at_right (Y : C') (α : T.Hom (V.pre (BoxCat.right C Y)))
    (D : Dia C) (y : U.obj Y)
    (h : ∀ i x, p.app (D.X i) Y x y = α.app _ x) (x) :
    p.eval D (of Y) x y = (D.boxOf Y).hom.eval V (α.eval D x) := by
  refine eval_ext fun i => ?_
  change p.app (D.X i.1) Y (D.get T x i.1) y =
    V.pull (𝟙 (D.X i.1,Y)) (D.get (V.pre (BoxCat.right C Y)) (α.eval D x) i.1)
  rw [V.pull_id, h, α.get_eval₀]

lemma ev_at_right (Y : C') (α : T.Hom (V.pre (BoxCat.right C Y)))
    (D : Dia C) (y) (cy : (U.obj Y).Cycle y)
    (h : ∀ i x, p.app (D.X i) Y x y = α.app _ x) (x) :
    p.ev D (of Y) x ((U.obj Y).cl y cy) =
      (D.boxOf Y).hom.ev V (α.ev D x) :=
  DG.Pair.H_at_right (p.eval D (of Y))
    (α.eval D) ((D.boxOf Y).hom.eval V) y cy (p.eval_at_right Y α D y h) x

end Bipair
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
