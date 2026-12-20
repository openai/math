module

public import OAI.NumberTheory.BSD.C06.Lex.Defs

/-!
# Lax maps of section functors; lexification

Given a LexMod F and additive functor P (not necessarily left exact),
we consider natural transformations from P ∘ F into a LexMod G.
A universal such transformation exhibits G as the lexification of P ∘ F.

We also provide a total choice of lexification and unit; across choices
only the universal property matters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness Stage

variable {S : LexChart} {C D E : Stage}

/-- Natural transformation P ∘ F → G. -/
structure LaxMap (P : AddFun C D) (F : LexMod S C) (G : LexMod S D) where
  app (U : S.Obj) : P.obj (F.obj U) ⟶ₒ G.obj U
  naturality (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (app V).comp (P.map (F.map U V f)) = (G.map U V f).comp (app U)

namespace LaxMap

variable {P : AddFun C D} {F : LexMod S C} {G : LexMod S D}

/-- Postcompose a lax map. -/
def post (l : LaxMap P F G) {H : LexMod S D} (t : G.Hom H) : LaxMap P F H where
  app U := (t.app U).comp (l.app U)
  naturality U V f := by
    rw [Obj.Hom.assoc, l.naturality, ←Obj.Hom.assoc, t.naturality, Obj.Hom.assoc]

@[simp] theorem post_app (l : LaxMap P F G) {H : LexMod S D} (t : G.Hom H) (U : S.Obj) :
    (l.post t).app U = (t.app U).comp (l.app U) := rfl

instance : Zero (LaxMap P F G) := ⟨⟨fun _ => 0, by intros; simp⟩⟩

@[simp] theorem zero_app (U : S.Obj) : (0 : LaxMap P F G).app U = 0 := rfl

@[ext] theorem ext {l m : LaxMap P F G} (h : ∀ U, l.app U = m.app U) : l = m := by
  cases l; cases m; cases funext h; rfl

/-- The unit property: every P ∘ F → H factors through l uniquely. -/
def Universal (l : LaxMap P F G) : Prop :=
  ∀ H : LexMod S D, Function.Bijective (l.post (H := H))

end LaxMap

variable (F : LexMod S C) (P : AddFun C D)

/-- Existence of lexification. -/
def Lexifies : Prop :=
  ∃ G, ∃ l : LaxMap P F G, l.Universal

open scoped Classical in
def lexData : Σ G, LaxMap P F G :=
  if h : F.Lexifies P then ⟨h.choose, h.choose_spec.choose⟩ else ⟨0,0⟩

/-- A choice of lexification. If none exists, zero. -/
@[implicit_reducible] def lexify : LexMod S D := (lexData F P).1

/-- The chosen unit. -/
def lexUnit : LaxMap P F (F.lexify P) := (lexData F P).2

theorem Lexifies.universal {F : LexMod S C} {P : AddFun C D} (h : F.Lexifies P) :
    (F.lexUnit P).Universal := by
  change LaxMap.Universal (F.lexData P).2
  rw [lexData, dite_eq_left h]
  exact h.choose_spec.choose_spec

end OAI.NumberTheory.BSD.LexMod
