module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Basic
public import OAI.NumberTheory.BSD.Cat.Tensor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage

universe u

inductive Tier | lo | mid | hi
inductive Edge | loMid | midHi | loHi
inductive Layer | single | double

@[implicit_reducible]
def Edge.src : Edge → Tier
  | .loMid | .loHi => .lo
  | .midHi => .mid

@[implicit_reducible]
def Edge.dst : Edge → Tier
  | .loMid => .mid
  | .midHi | .loHi => .hi

@[implicit_reducible]
def Edge.layer : Edge → Layer
  | .loMid | .midHi => .single
  | .loHi => .double

/-- Shapes and split relations for a system of padding factors. -/
structure PadShape where
  shape : Layer → Shape.{0,0}
  VSplit : (shape .single).Vtx → (shape .single).Vtx → (shape .double).Vtx → Prop
  LSplit : (shape .single).Lbl → (shape .single).Lbl → (shape .double).Lbl → Prop

/-- A system of padding factors. -/
structure Padding (Λ : PadShape) (C : Stage) [C.Tensor] where
  layer (l : Layer) : Rep (Λ.shape l) C
  split {x y z} (s : Λ.VSplit x y z) :
    (layer .double).obj z ≅ₒ ((layer .single).obj x ⊗ₒ (layer .single).obj y)
  naturality {x y z x' y' z' a b c}
    (s : Λ.VSplit x y z) (s' : Λ.VSplit x' y' z') (h : Λ.LSplit a b c)
    (ha : (Λ.shape .single).Has x a x') (hb : (Λ.shape .single).Has y b y')
    (hc : (Λ.shape .double).Has z c z') :
    (split s').hom ∘ₒ (layer .double).map c hc =
      (layer .single).map a ha ⊗ₕ (layer .single).map b hb ∘ₒ (split s).hom

/-- Shapes and split relations for a family over a padding shape. -/
structure FamShape (Λ : PadShape) where
  shape : Tier → Shape.{0,u}
  VSplit (e : Edge) :
    (shape e.src).Vtx → (Λ.shape e.layer).Vtx → (shape e.dst).Vtx → Prop
  LSplit (e : Edge) :
    (shape e.src).Lbl → (Λ.shape e.layer).Lbl → (shape e.dst).Lbl → Prop

variable {Λ : PadShape} {C : Stage} [C.Tensor]

/-- Data padding a family. -/
structure Pads (F : FamShape Λ) (Y : Padding Λ C) (D : ∀ t, Rep (F.shape t) C) where
  split (e : Edge) {x y z} (s : F.VSplit e x y z) :
    (D e.dst).obj z ≅ₒ ((D e.src).obj x ⊗ₒ (Y.layer e.layer).obj y)
  naturality (e : Edge) {x y z x' y' z' a b c}
    (s : F.VSplit e x y z) (s' : F.VSplit e x' y' z') (h : F.LSplit e a b c)
    (ha : (F.shape e.src).Has x a x') (hb : (Λ.shape e.layer).Has y b y')
    (hc : (F.shape e.dst).Has z c z') :
    (split e s').hom ∘ₒ (D e.dst).map c hc =
      (D e.src).map a ha ⊗ₕ (Y.layer e.layer).map b hb ∘ₒ (split e s).hom
  assoc {x y z xy yz xyz}
    (s₁ : F.VSplit .loMid x y xy) (s₂ : F.VSplit .midHi xy z xyz)
    (s₃ : F.VSplit .loHi x yz xyz) (s₄ : Λ.VSplit y z yz) :
    (((D .lo).obj x).assoc ((Y.layer .single).obj y) ((Y.layer .single).obj z)).hom ∘ₒ
        (split .loMid s₁).hom ⊗ₕ ((Y.layer .single).obj z).id ∘ₒ (split .midHi s₂).hom =
      ((D .lo).obj x).id ⊗ₕ (Y.split s₄).hom ∘ₒ (split .loHi s₃).hom

/-- Family of diagrams on three tiers with split identifications, compatible
with the given padding factors and their splits. -/
structure Family (F : FamShape Λ) (Y : Padding Λ C) where
  tier (t : Tier) : Rep (F.shape t) C
  pads : Pads F Y tier

variable {F : FamShape Λ} {Y : Padding Λ C}

namespace Family

@[ext] structure Hom (D E : Family F Y) where
  tier t : D.tier t ⟶ᵣ E.tier t
  comm (e : Edge) {x y z} (s : F.VSplit e x y z) :
    (E.pads.split e s).hom ∘ₒ (tier e.dst).app z =
      (tier e.src).app x ⊗ₕ ((Y.layer e.layer).obj y).id ∘ₒ (D.pads.split e s).hom

@[ext] structure Iso (D E : Family F Y) where
  tier t : D.tier t ≅ᵣ E.tier t
  comm (e : Edge) {x y z} (s : F.VSplit e x y z) :
    (E.pads.split e s).hom ∘ₒ ((tier e.dst).app z).hom =
      ((tier e.src).app x).hom ⊗ₕ ((Y.layer e.layer).obj y).id ∘ₒ (D.pads.split e s).hom

@[ext] structure Cut (D : Family F Y) where
  tier t : (D.tier t).Cut
  map_split (e : Edge) {x y z} (s : F.VSplit e x y z) :
    (D.pads.split e s).hom.map ((tier e.dst).app z) =
      ((Y.layer e.layer).obj y).tensRight.cut ((tier e.src).app x)

end Family

namespace FamShape

/-- Maps respecting splits, with fixed padding shapes. -/
@[ext] structure Hom (G : FamShape Λ) (F : FamShape Λ) where
  tier t : (G.shape t).Hom (F.shape t)
  vsplit (e : Edge) {x y z} (s : G.VSplit e x y z) :
    F.VSplit e ((tier e.src).vtx x) y ((tier e.dst).vtx z)
  lsplit (e : Edge) {a b c} (h : G.LSplit e a b c) :
    F.LSplit e ((tier e.src).lbl a) b ((tier e.dst).lbl c)

@[implicit_reducible] def id (F : FamShape Λ) : F.Hom F where
  tier t := (F.shape t).id
  vsplit _ {_ _ _} s := s
  lsplit _ {_ _ _} h := h

@[implicit_reducible]
def Hom.comp {G : FamShape Λ} {H : FamShape Λ} (p : G.Hom F) (q : H.Hom G) : H.Hom F where
  tier t := (p.tier t).comp (q.tier t)
  vsplit e {_ _ _} s := p.vsplit e (q.vsplit e s)
  lsplit e {_ _ _} h := p.lsplit e (q.lsplit e h)

end FamShape

variable {G : FamShape Λ}

@[implicit_reducible]
def Pads.pre {D : ∀ t, Rep (F.shape t) C} (S : Pads F Y D) (p : G.Hom F) :
    Pads G Y (fun t => (D t).pre (p.tier t)) where
  split e {_ _ _} s := S.split e (p.vsplit e s)
  naturality e {_ _ _ _ _ _ _ _ _} s s' h ha hb hc :=
    S.naturality e (p.vsplit e s) (p.vsplit e s') (p.lsplit e h)
      ((p.tier _).has ha) hb ((p.tier _).has hc)
  assoc s₁ s₂ s₃ s₄ := S.assoc (p.vsplit _ s₁) (p.vsplit _ s₂) (p.vsplit _ s₃) s₄

namespace Family

@[implicit_reducible]
def pre (D : Family F Y) (p : G.Hom F) : Family G Y where
  tier t := (D.tier t).pre (p.tier t)
  pads := D.pads.pre p

variable {D E : Family F Y}

def Hom.pre (φ : D.Hom E) (p : G.Hom F) : (D.pre p).Hom (E.pre p) where
  tier t := (φ.tier t).pre (p.tier t)
  comm e {_ _ _} s := φ.comm e (p.vsplit e s)

def Iso.pre (r : D.Iso E) (p : G.Hom F) : (D.pre p).Iso (E.pre p) where
  tier t := (r.tier t).pre (p.tier t)
  comm e {_ _ _} s := r.comm e (p.vsplit e s)

@[implicit_reducible]
def Cut.pre (U : D.Cut) (p : G.Hom F) : (D.pre p).Cut where
  tier t := (U.tier t).pre (p.tier t)
  map_split e {_ _ _} s := U.map_split e (p.vsplit e s)

end Family

end OAI.NumberTheory.BSD.C05
