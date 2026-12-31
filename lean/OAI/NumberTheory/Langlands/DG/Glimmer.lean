module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import Mathlib.Order.Filter.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # Eventual isomorphism of quiver diagrams -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory Filter

variable {I : Type*} {C D : I → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)]
  {G H : Graph}

/-- A family of isomorphisms between quiver diagrams: isomorphism and
naturality are imposed *one vertex/edge at a time*. -/
structure Glimmer (l : Filter I) (x y : ∀ i, G.Rep (C i)) where
  app (i) (v) : (x i).obj v ⟶ (y i).obj v
  iso (v) : ∀ᶠ i in l, IsIso (app i v)
  nat {v w} (e : G.edge v w) :
    ∀ᶠ i in l, (x i).map e ≫ app i w = app i v ≫ (y i).map e

def Glimmers (l : Filter I) (x y : ∀ i, G.Rep (C i)) : Prop :=
  Nonempty (Glimmer l x y)

variable {l : Filter I} {x y z : ∀ i, G.Rep (C i)}

namespace Glimmer

def ofIso (f : ∀ i, x i ≅ y i) : Glimmer l x y where
  app i := (f i).hom.app
  iso _ := .of_forall fun _ => inferInstance
  nat _ := .of_forall fun i => (f i).hom.naturality _

def pre (f : Glimmer l x y) (a : Graph.Map H G) :
    Glimmer l (fun i => (x i).pre a) (fun i => (y i).pre a) where
  app i v := f.app i (a.obj v)
  iso _ := f.iso _
  nat e := f.nat (a.map e)

def post (f : Glimmer l x y) (F : ∀ i, C i ⥤ D i) :
    Glimmer l (fun i => (x i).post (F i)) (fun i => (y i).post (F i)) where
  app i v := (F i).map (f.app i v)
  iso v := (f.iso v).mono fun _ _ => inferInstance
  nat e := (f.nat e).mono fun i h => by
    simpa using congrArg (F i).map h

def trans (f : Glimmer l x y) (g : Glimmer l y z) : Glimmer l x z where
  app i v := f.app i v ≫ g.app i v
  iso v := by
    filter_upwards [f.iso v, g.iso v] with i a b
    infer_instance
  nat e := by
    filter_upwards [f.nat e, g.nat e] with i a b
    rw [← Category.assoc, a, Category.assoc, b, ← Category.assoc]

open Classical in
def symm [∀ i, Limits.HasZeroMorphisms (C i)] (f : Glimmer l x y) : Glimmer l y x where
  app i v := if _ : IsIso (f.app i v) then inv (f.app i v) else 0
  iso v := (f.iso v).mono fun _ h => by rw [dite_eq_left h]; infer_instance
  nat {v w} e := by
    filter_upwards [f.nat e, f.iso v, f.iso w] with i a b c
    rw [dite_eq_left b, dite_eq_left c, ← cancel_epi (f.app i v),
        ← Category.assoc, ← a]
    simp

end Glimmer

namespace Glimmers

theorem of_iso (f : ∀ i, Nonempty (x i ≅ y i)) : Glimmers l x y :=
  ⟨Glimmer.ofIso (fun i => (f i).some)⟩

theorem refl : Glimmers l x x :=
  of_iso fun _ => ⟨.refl _⟩

theorem pre (f : Glimmers l x y) (a : Graph.Map H G) :
    Glimmers l (fun i => (x i).pre a) (fun i => (y i).pre a) :=
  ⟨f.some.pre _⟩

theorem post (f : Glimmers l x y) (F : ∀ i, C i ⥤ D i) :
    Glimmers l (fun i => (x i).post (F i)) (fun i => (y i).post (F i)) :=
  ⟨f.some.post _⟩

theorem trans (f : Glimmers l x y) (g : Glimmers l y z) : Glimmers l x z :=
  ⟨f.some.trans g.some⟩

variable [∀ i, Limits.HasZeroMorphisms (C i)]

theorem symm (f : Glimmers l x y) : Glimmers l y x :=
  ⟨f.some.symm⟩

theorem of_partial (p : I → G.Obj → Prop) (hp : ∀ v, ∀ᶠ i in l, p i v)
    (f : ∀ i v, p i v → ((x i).obj v ≅ (y i).obj v))
    (h : ∀ {v w} (e : G.edge v w), ∀ᶠ i in l, ∀ (a b),
      (x i).map e ≫ (f i w b).hom = (f i v a).hom ≫ (y i).map e) :
    Glimmers l x y := by
  classical
  refine ⟨⟨fun i v => if a : p i v then (f i v a).hom else 0, ?_, ?_⟩⟩
  · intro v
    filter_upwards [hp v] with i a
    rw [dite_eq_left a]
    infer_instance
  · intro v w e
    filter_upwards [h e, hp v, hp w] with i c a b
    rw [dite_eq_left a, dite_eq_left b]
    exact c a b

theorem of_eventually (h : ∀ᶠ i in l, Nonempty (x i ≅ y i)) : Glimmers l x y :=
  of_partial (fun i _ => Nonempty (x i ≅ y i)) (fun _ => h)
    (fun _ v a => Graph.Rep.isoAt a.some v)
    (fun e => .of_forall fun _ a _ => a.some.hom.naturality e)

end Glimmers
end OAI.NumberTheory.Langlands.DG
