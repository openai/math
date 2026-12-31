module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Invariant ideals -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X}

namespace GD

/-- Composition on maps. -/
def stackArr (G : GD X) (a b : Y ⟶ G.arr) (h : a ≫ G.tgt = b ≫ G.src) : Y ⟶ G.arr where
  app y := G.comp (a.app y) (b.app y) (congrArg (fun t => t.app y) h)
  naturality _ _ := (comp_congr _ (a.naturality ..) (b.naturality ..)).trans (G.map_comp ..).symm

lemma stackEdge {a b : Y ⟶ G.arr} (h) :
    G.stackArr a b h ≫ G.src = a ≫ G.src ∧ G.stackArr a b h ≫ G.tgt = b ≫ G.tgt :=
  ⟨Space.hom_ext fun _ _ => G.src_comp .., Space.hom_ext fun _ _ => G.tgt_comp ..⟩

/-- Source/target images of an ideal coincide. -/
def KeepsIdeal (G : GD X) (I : QIdeal X) : Prop := I.pull G.src = I.pull G.tgt

variable {I : QIdeal X}

lemma KeepsIdeal.pull (h : G.KeepsIdeal I) (a : Y ⟶ G.arr) :
    I.pull (a ≫ G.src) = I.pull (a ≫ G.tgt) :=
  congrArg (QIdeal.pull · a) h

lemma KeepsIdeal.val (h : G.KeepsIdeal I) {A} (a : G.arr A) :
    I.val (G.src.app a) = I.val (G.tgt.app a) :=
  congrArg (QIdeal.val · a) h

lemma keepsIdeal_of_le (h : I.pull G.tgt ≤ I.pull G.src) : G.KeepsIdeal I :=
  le_antisymm (fun _ a => by simpa using h (G.inv.app a)) h

lemma KeepsIdeal.map (h : G.KeepsIdeal I) {H : GD Y} {f : Y ⟶ X} (m : Map H G f) :
    H.KeepsIdeal (I.pull f) :=
  QIdeal.ext fun a => by simpa using h.val (m.arr.app a)

end GD
end OAI.NumberTheory.Langlands.AG
