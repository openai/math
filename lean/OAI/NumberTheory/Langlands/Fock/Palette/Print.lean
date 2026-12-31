module

public import OAI.NumberTheory.Langlands.Fock.Chart
public import OAI.NumberTheory.Langlands.Fock.Wallpaper

/-! Test-level comparisons required on seed vertices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fock
open _root_.CategoryTheory DG

variable {V : Type} (wire : V → V → Type) (D : DGCat.{0})

/-- A representation of the wire graph. -/
structure Palette where
  obj : V → D.Obj
  arr : ∀ {s t}, wire s t → (obj s ⟶ obj t)

variable {wire D} {B : DGCat.{0}}

namespace Palette

variable (b : Palette wire B)

/-- Action of an enhanced functor. -/
@[instance_reducible]
def push (π : Enh B D) : Palette wire D where
  obj s := π.ob (b.obj s)
  arr r := π.h.map (b.arr r)

abbrev line {s t} (r : wire s t) : Cord B := cord (b.arr r)

end Palette

variable {A : DGCat.{0}} {E : Ac.{0}} {X : Type} {tick : X → X → Type}
    {w : Wallpaper E wire tick}

namespace Palette

variable (b : Palette wire D)

/-- Comparison data on displayed wires: compatible with the action on
vertices. -/
structure Tint (j : E ⥤ A.Obj) {m} (f : w.Move m) (M : Bia A D D) where
  atWire : E → V → Cord D
  link (x s) : (atWire x s).Links (M.obj (j.obj x) (b.obj s)) (b.obj (f.dest x s))
  nat {x y s t} (g : Mor x y) (r : wire s t) :
    M.twin (seedArrow j g) (b.line r) ≫ₛ atWire y t =
      atWire x s ≫ₛ b.line (f.send g r)

variable {j : E ⥤ A.Obj} {m₁ m₂ m₃ m₄ : BiAF E E E}
    {Q R S : Bia A D D} {f : w.Move m₂} {g : w.Move m₃} {h : w.Move m₄}

/-- Associativity equation after comparison: a witness on wires. -/
def Tinted (p : Weft j m₁) (q : b.Tint j f Q) (r : b.Tint j g R) (s : b.Tint j h S)
    (a : A.Obj → A.Obj → D.Obj → Cord D) : Prop :=
  ∀ x y i, ∃ z : wire (f.dest (m₁ x y) i) (h.dest x (g.dest y i)),
    q.atWire (m₁ x y) i ≫ₛ b.line z =
      Q.twin (p.cmp x y) (.id (b.obj i)) ≫ₛ
        a (j.obj x) (j.obj y) (b.obj i) ≫ₛ
        S.twin (.id (j.obj x)) (r.atWire y i) ≫ₛ s.atWire x (g.dest y i)

end Palette

end OAI.NumberTheory.Langlands.Fock
