module

public import OAI.NumberTheory.Langlands.Shape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Words

A word is a finite **nonempty** context of tensor positions labelled by wire types.
A placement embeds the positions into the wire name supply, respecting type.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Nonempty word. -/
structure Word extends Ctx Tag where
  ne : Nonempty toCtx.pos

namespace Word

abbrev leaf (t : Tag) : Word where
  toCtx := .leaf t
  ne := ⟨()⟩

abbrev pair (X Y : Word) : Word where
  toCtx := X.toCtx.pair Y.toCtx
  ne := X.ne.map Sum.inl

/-- Arrow: embed positions respecting wire types. -/
abbrev Ar (X Y : Word) := Ctx.Emb X.toCtx Y.toCtx

abbrev refl (X : Word) : X.Ar X := Ctx.Emb.refl _

abbrev inl (X Y : Word) : X.Ar (X.pair Y) := Ctx.Emb.inl ..

abbrev inr (X Y : Word) : Y.Ar (X.pair Y) := Ctx.Emb.inr ..

variable {X Y Z : Word}

/-- Sequential composition (alias of `Ctx.Emb.trans`, assists unification). -/
abbrev Ar.seq (f : X.Ar Y) (g : Y.Ar Z) : X.Ar Z := f.trans g

/-- Placement of a word at distinct names, respecting types. -/
structure Placement (X : Word) where
  wire : X.pos → Wire
  injective : Function.Injective wire
  tag : ∀ i, (wire i).tag = X.lab i

@[ext]
theorem Placement.ext {e e' : X.Placement} (h : ∀ i, e.wire i = e'.wire i) : e = e' := by
  cases e; cases e'; congr; exact funext h

def Placement.range (e : X.Placement) : Set Wire := Set.range e.wire


def Placement.pull (e : Y.Placement) (f : X.Ar Y) : X.Placement where
  wire i := e.wire (f i)
  injective := e.injective.comp f.injective
  tag i := (e.tag _).trans (f.lab i)

instance : MulAction Sym X.Placement where
  smul g e := {
    wire := fun i => g • e.wire i
    injective := (MulAction.injective g).comp e.injective
    tag := e.tag
  }
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end Word

/-- Single-wire placement. -/
def Wire.place (w : Wire) : (Word.leaf w.tag).Placement where
  wire _ := w
  injective := fun _ _ _ => rfl
  tag _ := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
