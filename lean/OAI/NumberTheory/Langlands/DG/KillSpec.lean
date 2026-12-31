module

public import OAI.NumberTheory.Langlands.DG.Kill
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Marked shape of a dg category with vertices to kill

Interface for reading off evaluated diagrams on the underlying homotopy
category. Used for projective probes (P4).
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

/-- Specification of vertices to be killed. -/
structure KillSpec (C : DGCat.{0}) where
  rel : C.Obj → Prop

namespace KillSpec

variable {A B C : DGCat.{0}} (P : KillSpec A) (Q : KillSpec B) (R : KillSpec C)
  {D : DGCat}

/-- Shape of diagrams killing the specified vertices. -/
abbrev shape : Shape := A.bar.kill P.rel

/-- Canonical map. -/
abbrev incl : A.bar.Hom P.shape := (A.bar.zeros P.rel).incl

/-- Underlying enhanced functor of a diagram. -/
abbrev under (f : Diag P.shape D) : Enh A D := (P.incl.pull D).obj f

/-- Promote a functor killing the vertices. -/
abbrev lift (F : Enh A D) (h : ∀ X, P.rel X → IsZero (F.ob X)) : Diag P.shape D :=
  Shape.promoteKill F h

lemma killed (f : Diag P.shape D) (X) (hx : P.rel X) : IsZero (f.ob X) := Shape.killed f X hx

lemma under_lift (F : Enh A D) (h) : P.under (P.lift F h) = F :=
  (A.bar.zeros P.rel).pull_promote F ((A.bar.holds_zeros _ F).mpr h)

lemma under_injective : Function.Injective (P.under (D := D)) :=
  (A.bar.zeros P.rel).injective

lemma under_comp (F : Enh B D) (f : Diag P.shape B) :
    P.under (F.comp f) = F.comp (P.under f) :=
  DGCat.Obj.pull_comp ..

/-- Evaluated functor on the homotopy category. -/
abbrev read (f : Diag P.shape D) : A.Obj ⥤ D.Obj := (P.under f).h

lemma read_lift (F : Enh A D) (h) : P.read (P.lift F h) = F.h := by
  rw [read, P.under_lift]

lemma read_comp (F : Enh B D) (f : Diag P.shape B) :
    P.read (F.comp f) = P.read f ⋙ F.h := by
  rw [read, P.under_comp, F.comp_h]

lemma read_naturality {f g : Diag P.shape D} (α : f ⟶ g) {X Y : A.Obj} (s : X ⟶ Y) :
    (P.read f).map s ≫ atV α Y = atV α X ≫ (P.read g).map s := by
  have h := atV_nat ((P.incl.pull D).h.map α) s
  rw [atV_pull, atV_pull] at h
  exact h

open CategoryTheory.Functor

/-- Evaluation functors on diagrams, parameterized by homotopy-category objects. -/
@[instance_reducible]
def panel (D : DGCat) : A.Obj ⥤ (Diag P.shape D ⥤ D.Obj) where
  obj X := (vert D (K := P.shape) X).h
  map s :=
    { app := fun f => (P.read f).map s
      naturality := fun _ _ α => (P.read_naturality α s).symm }
  map_id X := NatTrans.ext <| funext fun f => (P.read f).map_id X
  map_comp s t := NatTrans.ext <| funext fun f => (P.read f).map_comp s t

/-- Enhanced functor respects the kill specs. -/
def Allows (F : Enh A B) : Prop :=
  ∀ ⦃D : DGCat.{0}⦄ (f : Diag Q.shape D), ∀ X, P.rel X → IsZero (f.ob (F.ob X))

lemma allows_of_rel (F : Enh A B) (h : ∀ X, P.rel X → Q.rel (F.ob X)) :
    P.Allows Q F := fun _ f X hx => Q.killed f _ (h X hx)

lemma allows_eta : P.Allows P A.eta := P.allows_of_rel _ _ (fun _ h => h)

namespace Allows

variable {P Q R} {F : Enh A B} {G : Enh B C}

/-- Induced map of shapes. -/
@[instance_reducible]
def map (h : P.Allows Q F) : P.shape.Hom Q.shape :=
  Shape.liftKill (Q.incl.comp F.barMap) (fun f => h f)

lemma map_incl (h : P.Allows Q F) :
    h.map.comp P.incl = Q.incl.comp F.barMap := rfl

lemma map_eta (h : P.Allows P A.eta) : h.map = .id _ := by
  suffices h.map.comp P.incl = (Shape.Hom.id P.shape).comp P.incl from
    (A.bar.zeros P.rel).epi this
  rw [h.map_incl, DGCat.eta_barMap_id, Shape.Hom.comp_id, Shape.Hom.id_comp]

lemma comp (k : Q.Allows R G) (h : P.Allows Q F) : P.Allows R (G.comp F) := by
  intro D f X hx
  exact h ((k.map.pull D).obj f) X hx

lemma map_comp (k : Q.Allows R G) (h : P.Allows Q F) :
    (k.comp h).map = k.map.comp h.map := by
  suffices (k.comp h).map.comp P.incl = (k.map.comp h.map).comp P.incl from
    (A.bar.zeros P.rel).epi this
  rw [map_incl, Shape.Hom.comp_assoc, map_incl, ← Shape.Hom.comp_assoc, map_incl,
    DGCat.Obj.comp_barMap, Shape.Hom.comp_assoc]

lemma map_congr (h : P.Allows Q F) {F'} (h' : P.Allows Q F') (e : F = F') :
    h.map = h'.map := by cases e; rfl

lemma map_square (h : P.Allows Q F) (D : DGCat) :
    (P.incl.pull D).comp (h.map.pull D) = (F.pre D).comp (Q.incl.pull D) := by
  rw [← Shape.Hom.comp_pull, map_incl, Shape.Hom.comp_pull]
  rfl

lemma under_pull (h : P.Allows Q F) (f : Diag Q.shape D) :
    P.under ((h.map.pull D).obj f) = (Q.under f).comp F :=
  congrArg (fun S => Strict.obj S f) (h.map_square D)

lemma read_pull (h : P.Allows Q F) (f : Diag Q.shape D) :
    P.read ((h.map.pull D).obj f) = F.h ⋙ Q.read f := by
  rw [read, h.under_pull, DGCat.Obj.comp_h]

private lemma nat_ext {X Y : Type*} [Category* X] [Category* Y]
    {u v u' v' : X ⥤ Y} (hu : u = u') (hv : v = v') {p : u ⟶ v} {q : u' ⟶ v'}
    (h : ∀ x, p.app x ≍ q.app x) : p ≍ q := by
  subst u'; subst v'
  exact heq_of_eq (NatTrans.ext (funext fun x => eq_of_heq (h x)))

lemma panel_ext {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    {u v : X ⥤ Y ⥤ Z} (h : ∀ y, u.flip.obj y = v.flip.obj y)
    (k : ∀ {y y'} (f : y ⟶ y') x, (u.flip.map f).app x ≍ (v.flip.map f).app x) : u = v := by
  suffices e : u.flip = v.flip from congrArg CategoryTheory.Functor.flip e
  exact Functor.hext h fun _ _ f => nat_ext (h _) (h _) (k f)

lemma panel_pull (h : P.Allows Q F) (D : DGCat) :
    P.panel D ⋙ (whiskeringLeft ..).obj (h.map.pull D).h = F.h ⋙ Q.panel D :=
  panel_ext (fun f => h.read_pull f) (fun α X => heq_of_eq (atV_pull h.map α X))

end Allows

lemma panel_pre (f : Diag P.shape B) (D : DGCat) :
    P.panel D ⋙ (whiskeringLeft ..).obj (f.pre D).h = P.read f ⋙ (underlying B D).flip :=
  Allows.panel_ext (fun F => P.read_comp F f) (fun α X => heq_of_eq (atV_pre f α X))

end KillSpec
end OAI.NumberTheory.Langlands.DG
