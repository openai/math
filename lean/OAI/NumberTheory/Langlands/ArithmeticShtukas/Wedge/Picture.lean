module

public import OAI.CategoryTheory.Langlands.Form.LensCap
public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Uniform tickets of a family of pictures

A small unpriced syntax for the wedge meshing step.
A picture has seeds indexed by G and hence tests every Form.Ticket.
We track whether a single ticket can be transported across many pictures,
naturally in a family of arrows.

Intended station semantics: Bare seal with generators; simulation by
seed formula. See Pane, Envelope for the wage context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

structure Picture (G : Graph) where
  C : DGCat.{0}
  [stable : Stable C]
  gen : G.Rep C.Obj

attribute [instance] Picture.stable

namespace Picture

open CategoryTheory.Langlands LatticeModifications

variable {G H : Graph}

/-- Evaluation of a ticket. -/
def see (X : Picture G) (a : Form.Ticket G) : X.C.Obj :=
  a.eval (C := X.C.triCat) X.gen

/-- Transport ticket a to ticket b along the given arrow. -/
def Sends (X : Picture G) (Y : Picture H) (f : X.C ⟶ Y.C)
    (a : Form.Ticket G) (b : Form.Ticket H) : Prop :=
  Nonempty (f.obj (X.see a) ≅ Y.see b)

variable {I : Type*}

/-- Uniform ticket transport across a family of pictures.
Arrows may be arbitrary and I often expresses "qualifying readers". -/
def Pass (X : I → Picture G) (Y : I → Picture H) (f : ∀ i, (X i).C ⟶ (Y i).C) : Prop :=
  ∀ a, ∃ b, ∀ i, (X i).Sends (Y i) (f i) a b

lemma sends_id (X : Picture G) (a) : X.Sends X (𝟙 _) a a :=
  ⟨DMap.objId ..⟩

variable {K : Graph}

lemma Sends.comp {X : Picture G} {Y : Picture H} {Z : Picture K}
    {f g a b c} (s : X.Sends Y f a b) (t : Y.Sends Z g b c) :
    X.Sends Z (f ≫ g) a c :=
  ⟨f.objComp g _ ≪≫ g.h.mapIso s.some ≪≫ t.some⟩

lemma Sends.inverse {X : Picture G} {Y : Picture H} {f a b} (s : X.Sends Y f a b) [IsIso f] :
    Y.Sends X (inv f) b a :=
  ⟨(inv f).h.mapIso s.some.symm ≪≫ (f.hUnit.app _).symm⟩

lemma pass_id (X : I → Picture G) :
    Pass X X (fun _ => 𝟙 _) :=
  fun a => ⟨a,fun i => (X i).sends_id a⟩

variable {X : I → Picture G} {Y : I → Picture H} {f : ∀ i, (X i).C ⟶ (Y i).C}

lemma Pass.pre (p : Pass X Y f) {J : Type*} (r : J → I) :
    Pass (X ∘ r) (Y ∘ r) (fun j => f (r j)) := by
  intro a
  obtain ⟨b,s⟩ := p a
  exact ⟨b,fun j => s (r j)⟩

lemma Pass.comp {Z : I → Picture K} {g}
    (p : Pass X Y f) (q : Pass Y Z g) :
    Pass X Z (fun i => f i ≫ g i) := by
  intro a
  obtain ⟨b,s⟩ := p a
  obtain ⟨c,t⟩ := q b
  exact ⟨c,fun i => (s i).comp (t i)⟩

/-- Forward criterion: images carried by a uniform emission signal. -/
lemma pass_signal (s : Emission.Signal G H) (hs : s.Full)
    (carry : ∀ i, s.Carry ((X i).gen.post (f i).h) (Y i).gen) :
    Pass X Y f :=
  fun a => ⟨_,fun i =>
    a.post_carry (C := (X i).C.triCat) (D := (Y i).C.triCat)
      (f i).exact hs (carry i)⟩

end Picture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
