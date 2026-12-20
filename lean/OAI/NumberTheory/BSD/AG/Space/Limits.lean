module
public import OAI.NumberTheory.BSD.AG.Space.Spec

/-!
# Products, pieces, pullbacks

All these are strict on point coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

variable {W X Y Z : Space} {A : Type} [CommRing A] {R T : LR}

/-- Binary product. -/
@[implicit_reducible] def Space.prod (X Y : Space) : Space where
  pt R := X R × Y R
  plot p := Plot X (fun R i => (p R i).1) ∧ Plot Y (fun R i => (p R i).2)
  plot_res h f := ⟨X.plot_res h.1 f,Y.plot_res h.2 f⟩
  locality h := by
    constructor
    · apply X.locality
      intro R i
      obtain ⟨s,hu,h⟩ := h R i
      exact ⟨s,hu,fun f hf => (h f hf).1⟩
    · apply Y.locality
      intro R i
      obtain ⟨s,hu,h⟩ := h R i
      exact ⟨s,hu,fun f hf => (h f hf).2⟩
  through_point {R} x := by
    obtain ⟨u,⟨hu,hu'⟩,hu''⟩ := X.through_point x.1
    obtain ⟨v,⟨hv,hv'⟩,hv''⟩ := Y.through_point x.2
    refine ⟨fun R i => (u R i,v R i), ⟨⟨hu,hv⟩,Prod.ext hu' hv'⟩, ?_⟩
    rintro p ⟨⟨a,b⟩,h⟩
    rw [← hu'' _ ⟨a,congrArg _ h⟩, ← hv'' _ ⟨b,congrArg _ h⟩]


namespace Hom

@[implicit_reducible] def fst (X Y : Space) : Hom (X.prod Y) X where
  app x := x.1
  plot h := h.1

@[implicit_reducible] def snd (X Y : Space) : Hom (X.prod Y) Y where
  app x := x.2
  plot h := h.2

@[implicit_reducible] def pair (f : Hom Z X) (g : Hom Z Y) : Hom Z (X.prod Y) where
  app z := (f z,g z)
  plot h := ⟨f.plot h,g.plot h⟩

@[implicit_reducible] def prod (f : Hom W Y) (g : Hom X Z) : Hom (W.prod X) (Y.prod Z) :=
  pair (f.comp (fst _ _)) (g.comp (snd _ _))

@[simp] theorem fst_apply (p : X.prod Y R) : fst X Y p = p.1 := rfl
@[simp] theorem snd_apply (p : X.prod Y R) : snd X Y p = p.2 := rfl
@[simp] theorem pair_apply (f : Hom Z X) (g : Hom Z Y) (z : Z R) :
    (f.pair g) z = (f z,g z) := rfl
@[simp] theorem prod_apply (f : Hom W Y) (g : Hom X Z) (p : W.prod X R) :
    (f.prod g) p = (f p.1, g p.2) := rfl

end Hom



@[implicit_reducible] def overVia (A : Type) [CommRing A] {X Y : Space} (f : Hom X Y) [Over A Y] :
    Over A X :=
  ⟨f.reg.comp Over.scalar⟩

instance [Over A X] : Over A (X.prod Y) := overVia A (Hom.fst X Y)

section Pi
variable {ι : Type}

/-- Small product. -/
abbrev Space.pi (X : ι → Space) : Space where
  pt R := ∀ i, X i R
  plot p := ∀ i, Plot (X i) (fun R j => p R j i)
  plot_res h f i := (X i).plot_res (h i) f
  locality h i := by
    apply (X i).locality
    intro R j
    obtain ⟨s,hu,h⟩ := h R j
    exact ⟨s,hu,fun f hf => h f hf i⟩
  through_point {R} x := by
    refine ⟨fun T j i => (X i).through (x i) T j,
      ⟨fun i => (X i).plot_through (x i), funext fun i => (X i).through_id (x i)⟩, ?_⟩
    rintro p ⟨hp,h⟩
    funext T j i
    exact congrFun (congrFun (((X i).through_point (x i)).unique ⟨hp i,congrFun h i⟩
      ⟨(X i).plot_through _, (X i).through_id _⟩) T) j


namespace Hom

@[implicit_reducible] def proj (F : ι → Space) (i : ι) : Hom (Space.pi F) (F i) where
  app p := p i
  plot h := h i

variable {F : ι → Space}

@[implicit_reducible] def pi (g : ∀ i, Hom X (F i)) : Hom X (Space.pi F) where
  app p i := g i p
  plot h i := (g i).plot h

@[simp] theorem proj_apply (i : ι) (p : Space.pi F R) :
    proj F i p = p i := rfl

@[simp] theorem pi_apply (g : ∀ i, Hom X (F i)) (x : X R) (i : ι) :
    pi g x i = g i x := rfl
end Hom
end Pi

/-- Subspace cut out by a stable pointwise predicate. -/
structure Piece (X : Space) where
  has : ∀ {R : LR}, X R → Prop
  stable : ∀ {R T : LR} {x : X R}, has x → ∀ i : Spec R T, has (test x i)

namespace Piece

@[implicit_reducible] def space (P : Piece X) : Space where
  pt R := {x : X R // P.has x}
  plot p := Plot X (fun R i => (p R i).1)
  plot_res h f := X.plot_res h f
  locality h := X.locality h
  through_point {R} x := by
    refine ⟨fun _ i => ⟨test x.1 i,P.stable x.2 i⟩,
      ⟨X.plot_through _,Subtype.ext (X.through_id _)⟩, ?_⟩
    rintro p ⟨hp,h⟩
    have hu := (X.through_point x.1).unique ⟨hp,congrArg Subtype.val h⟩
      ⟨X.plot_through _,X.through_id _⟩
    exact funext fun T => funext fun i => Subtype.ext (congrFun (congrFun hu T) i)


@[implicit_reducible] def incl (P : Piece X) : Hom P.space X where
  app p := p.1
  plot h := h

@[implicit_reducible] def lift (P : Piece X) (f : Hom Y X) (h : ∀ {R} (x : Y R), P.has (f x)) :
    Hom Y P.space where
  app x := ⟨f x,h x⟩
  plot hy := f.plot hy

@[simp] theorem incl_apply (P : Piece X) (x : P.space R) : P.incl x = x.1 := rfl
@[simp] theorem lift_apply (P : Piece X) (f : Hom Y X) (h) (x : Y R) :
    P.lift f h x = ⟨f x,h x⟩ := rfl

instance [Over A X] (P : Piece X) : Over A P.space :=
  overVia A P.incl

@[implicit_reducible] def eq (f g : Hom X Y) : Piece X where
  has x := f x = g x
  stable {R T x} h i := by
    change f.comp (test x) i = g.comp (test x) i
    rw [← test_comp, ← test_comp, h]

end Piece

/-- Cartesian means a pullback. -/
structure Cart {P X Y Z : Space} (a : Hom P X) (b : Hom P Y) (f : Hom X Z) (g : Hom Y Z) :
    Prop where
  comm : f.comp a = g.comp b
  lifts : ∀ {T : Space} (u : Hom T X) (v : Hom T Y), f.comp u = g.comp v →
    ∃! w, a.comp w = u ∧ b.comp w = v

@[implicit_reducible] def fiberPiece (f : Hom X Z) (g : Hom Y Z) : Piece (X.prod Y) :=
  .eq (f.comp (Hom.fst X Y)) (g.comp (Hom.snd X Y))

/-- Fiber product. -/
@[implicit_reducible] def FP (f : Hom X Z) (g : Hom Y Z) := (fiberPiece f g).space


namespace FP
variable (f : Hom X Z) (g : Hom Y Z)

@[implicit_reducible] def fst : Hom (FP f g) X := (Hom.fst X Y).comp (fiberPiece f g).incl
@[implicit_reducible] def snd : Hom (FP f g) Y := (Hom.snd X Y).comp (fiberPiece f g).incl

@[implicit_reducible] def lift (u : Hom W X) (v : Hom W Y) (h : f.comp u = g.comp v) :
    Hom W (FP f g) :=
  (fiberPiece f g).lift (u.pair v)
    (fun x => congrArg (fun k : Hom W Z => k x) h)

instance [Over A X] : Over A (FP f g) := overVia A (fst f g)

theorem cart : Cart (fst f g) (snd f g) f g where
  comm := Hom.ext _ _ fun p => p.2
  lifts {T} u v h := by
    refine ⟨lift f g u v h, ⟨rfl,rfl⟩, ?_⟩
    rintro w ⟨rfl,rfl⟩
    rfl

end FP

def Hom.IsAff (f : Hom X Y) : Prop :=
  ∀ {A : Type} [CommRing A] (g : Hom (Spec A) Y), Affine (FP g f)

end OAI.NumberTheory.BSD.AG
