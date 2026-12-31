module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit

/-!
# Bridges in a passage

`Bridge p A B` means that B arises (non-canonically!)
as a limit of A, with specified comparison isomorphism from the canonical limit.
Hence one can speak of integral arrows passing to the limit, as well as the
cut-limit relation.

This file introduces definitions; properties are downstream.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

/-- Witness that B arises as a limit of A. -/
structure Bridge (p : Passage U R S) (A : ∀ i, (R i).Bundle) (B : S.Bundle) where
  ui : UI U A
  iso : IsoA (p.lim ui).obj B.obj

variable {A A' : ∀ i, (R i).Bundle} {B B' : S.Bundle}

namespace Passage

variable (p : Passage U R S)

def bridge (u : UI U A) : Bridge p A (p.lim u) :=
  ⟨u, IsoA.refl _⟩

def unit : Bridge p (fun i => (R i).unit) S.unit :=
  ⟨p.closed.unit, S.obj.iso p.bundleT.unit.symm⟩

def zero : Bridge p (fun _ => 0) 0 :=
  ⟨p.closed.zero, S.obj.iso p.bundleT.zeroIso⟩

end Passage

variable {p : Passage U R S}

namespace Bridge

variable (b : Bridge p A B)

def via (e : IsoA B.obj B'.obj) : Bridge p A B' := ⟨b.ui, b.iso.trans e⟩

def comp (b' : Bridge p A B') : IsoA B.obj B'.obj := b.iso.symm.trans b'.iso

@[instance_reducible]
def source : UISeq p.closed := UISeq.of _ b.ui

/-- Underlying middle bundle. -/
@[instance_reducible]
def mid : p.T.Bundle := p.core.bundle b.ui

/-- Comparison on right of span. -/
def right : IsoA (p.outMap.g b.mid.gen) B.gen :=
  (p.outMap.bundle b.mid).mapIso B b.iso

/-- Comparison on left of span. -/
def left : IsoA (p.s.g b.mid.gen) (p.core.g b.ui.gen) :=
  p.core.iso b.ui

variable (b' : Bridge p A' B')

/-- Operation passing integral arrows to the target. -/
def mor (f : ∀ i, Mor (A i).obj (A' i).obj) : Mor B.obj B'.obj :=
  b.iso.inv ≫ₐ S.obj.map (p.bundleT.map (UISeq.mor b.source b'.source f)) ≫ₐ b'.iso.hom

def tensor : Bridge p (fun i => (A i).tensor (A' i)) (B.tensor B') where
  ui := p.closed.tensor b.ui b'.ui
  iso := (S.obj.iso (p.bundleT.mul b.source b'.source).symm).trans
    (b.iso.tensor b'.iso)

def bip : Bridge p (fun i => (A i).bip (A' i)) (B.bip B') where
  ui := p.closed.bip b.ui b'.ui
  iso := (S.obj.iso (p.bundleT.bipIso b.source b'.source)).trans
    (bip.iso b.iso b'.iso)

/-- Cut passage relation. -/
def Cut (X : ∀ i, (A i).Cut) (Y : B.Cut) : Prop :=
  ∃ Z : b.mid.Cut, p.s.g.sub Z = p.core.wideCut b.ui X ∧
    b.right.hom.push (p.outMap.g.sub Z) = Y

/-- Relation on generic arrows. -/
def GenMor (f : ∀ i, Mor (A i).gen (A' i).gen) (g : Mor B.gen B'.gen) : Prop :=
  (b.bip b').Cut (fun i => (f i).graph) g.graph

end Bridge


/-- Convenience canonical bridge for a limit (vs passage): same `obj`, `gen`
as from `l.pass.bridge`, but using `l.bundle` as target. -/
def ALim.bridge {L : Arith} {s : Map S L} (l : ALim U R s) (u : UI U A) :
    Bridge l.pass A (l.bundle u) :=
  ⟨u, IsoA.refl _⟩

/-- Total cut operation for unrestricted limits. -/
def Bridge.cut {l : ALim U R (Map.id S)} (b : Bridge l.pass A B)
    (X : ∀ i, (A i).Cut) : B.Cut :=
  b.right.hom.push (l.wideCut b.ui X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
