module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Scene.SceneFunc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.FieldRead
import Mathlib.Algebra.MvPolynomial.Basic

/-!
From an affine comparison get a natural ring map, which intertwines
the readings of the function algebras of all affines. Endomorphisms
are trivial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}

variable {E : Display l}

namespace Scene

variable (S : Scene D C) (T : Scene E C) [IsSite D] [IsSite E]
variable {X Y Z : D.Test} {A B : C} {P Q U V : Aff k}

/-- Natural unital ring map. -/
structure OMap where
  app (A : C) : S.Func A →+* T.Func A
  natural {A B : C} (f : A ⟶ B) (b) : app A (S.comap f b) = T.comap f (app B b)

variable {S T}

lemma OMap.rigid [CharZero k] (c : S.OMap S) (a : S.Func A) : c.app A a = a := by
  let d (Q : Aff k) : Q.unop →+* Q.unop := (S.atPt (𝟙 (S.obj (S.low Q)))).toRingHom.comp
    ((c.app _).comp (S.liftFunc (S.low Q)).toRingHom)
  have h (Q : Aff k) (x : Q.unop) :
      S.liftFunc (S.low Q) (d Q x) = c.app _ (S.liftFunc (S.low Q) x) := S.lift_val _
  have nat {P Q : Aff k} (f : P ⟶ Q) (x : Q.unop) :
      d P (coeff f x) = coeff f (d Q x) := by
    apply (S.lift_bij (S.low P)).1
    let u := S.emit (X := S.low P) f
    have e : S.read (Y := S.low Q) u = f := S.read_emit _
    rw [← e,h]
    erw [← S.comap_lift, ← S.comap_lift,h,c.natural]

  have hd (Q) (x : _) : d Q x = x :=
    FieldRead.rigid (fun R => d (op R)) (fun f => nat f.op) x
  obtain ⟨f,rfl⟩ := S.represent_bij.2 a
  change c.app _ (S.comap f (S.liftFunc _ Polynomial.X)) = _
  erw [c.natural,← h,hd]
  rfl

lemma OMap.pair [CharZero k] (c : S.OMap T) (d : T.OMap S) (a : S.Func A) :
    d.app A (c.app A a) = a :=
  (show S.OMap S from
    ⟨fun X => (d.app X).comp (c.app X), fun _ _ => by simp [c.natural,d.natural]⟩).rigid a

/-- Coordinate comparison induces a ring comparison compatible with all
maps to affines. -/
lemma ring_of_compare {e : Retag k l} (s : S.aff ≅ e.functor ⋙ T.aff) :
    ∃ c : S.OMap T, ∀ {Q A} (u : A ⟶ S.aff.obj Q) (x : Q.unop),
      c.app A (S.sendFunc u x) =
        T.sendFunc (Q := e.obj Q) (u ≫ s.hom.app Q) x := by
  choose r hr using fun A => (S.represent_bij (A := A)).2
  let t {Q : Aff k} {A} (u : A ⟶ S.aff.obj Q) :=
    (T.sendFunc (Q := e.obj Q) (u ≫ s.hom.app Q)).toRingHom
  have post {Q P : Aff k} {A} (u : A ⟶ S.aff.obj Q) (f : Q ⟶ P) (x : P.unop) :
      t (u ≫ S.aff.map f) x = t u (coeff f x) := by
    unfold t
    erw [Category.assoc,s.hom.naturality,← Category.assoc]
    change T.sendFunc (_ ≫ T.aff.map (e.map f)) x = _
    erw [T.send_post]
    rfl
  let c (A : C) (a : S.Func A) := t (r A a) Polynomial.X
  have h {Q : Aff k} {A} (u : A ⟶ S.aff.obj Q) (x : Q.unop) :
      c A (S.sendFunc u x) = t u x := by
    let p : Q ⟶ line k := (CommAlgCat.ofHom (Polynomial.aeval x)).op
    have hp : coeff p Polynomial.X = x := Polynomial.aeval_X _
    have w : r A (S.sendFunc u x) = u ≫ S.aff.map p := by
      apply S.represent_bij.1
      rw [hr,represent,S.send_post,AlgHom.comp_apply,hp]
    unfold c
    erw [w,post,hp]

  have pair (A : C) (a b : S.Func A) :
      ∃ (Q : Aff k) (u : A ⟶ S.aff.obj Q) (x y : Q.unop),
        S.sendFunc u x = a ∧ S.sendFunc u y = b := by
    let Q := op (CommAlgCat.of k (MvPolynomial Bool k))
    obtain ⟨u,hu⟩ := S.send_bij (Q := Q) |>.2
      (MvPolynomial.aeval (fun t => if t then a else b))
    exact ⟨Q,u,MvPolynomial.X true,MvPolynomial.X false,
      by erw [hu,MvPolynomial.aeval_X]; rfl,
      by erw [hu,MvPolynomial.aeval_X]; rfl⟩
  let d (A : C) : S.Func A →+* T.Func A :=
    { toFun := c A
      map_one' := by simpa using h (r A 0) 1
      map_zero' := by simpa using h (r A 0) 0
      map_mul' := fun a b => by
        obtain ⟨_,_,_,_,rfl,rfl⟩ := pair A a b
        rw [← map_mul,h,h,h,map_mul]
      map_add' := fun a b => by
        obtain ⟨_,_,_,_,rfl,rfl⟩ := pair A a b
        rw [← map_add,h,h,h,map_add] }
  refine ⟨⟨d, ?_⟩, h⟩
  intro A B f a
  change c A (S.comap f a) = T.comap f (c B a)
  obtain ⟨Q,u,x,_,rfl,_⟩ := pair B a a
  rw [← AlgHom.comp_apply,← S.send_pre,h,h]
  dsimp only [t]
  erw [Category.assoc,T.send_pre]
  rfl

lemma OMap.unique [CharZero k] [CharZero l] (d : T.OMap S) :
    Subsingleton (S.OMap T) := by
  constructor
  rintro ⟨c,h⟩ ⟨c',h'⟩
  have i : S.OMap T := ⟨c,h⟩
  have e : c = c' := by
    funext A
    ext x : 1
    apply LeftInverse.injective (d.pair i)
    exact (OMap.pair (S := S) ⟨c,h⟩ d x).trans (OMap.pair (S := S) ⟨c',h'⟩ d x).symm
  subst c'
  rfl

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
