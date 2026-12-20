module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Locus
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketComp

/-!
# Coefficients with local conditions

`Seal`: pocket with additional local groups mapping to local
sections. Yields a cospan diagram. This is the input to the Selmer
cochain complex in our setting.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx

variable {S : Site} {S' : Site} {S'' : Site}

namespace OAI.NumberTheory.Transcendence.AbSh.Arrow

@[simp] lemma id_onGlobal (A : AbSh S) : (id A).onGlobal = .id _ := rfl

@[simp] lemma comp_onGlobal {A : AbSh S} {B : AbSh S'} {C : AbSh S''}
    (g : B.Arrow C) (f : A.Arrow B) :
    (g.comp f).onGlobal = g.onGlobal.comp f.onGlobal := rfl

end OAI.NumberTheory.Transcendence.AbSh.Arrow

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

universe u v w

structure Seal (S : Site.{u}) (T : Bool → Site.{u}) extends Pocket.{u,v} S T where
  D : Bool → AddCommGrpCat.{w}
  inc (v : Bool) : D v →+ (L v).Sections

namespace Seal

variable {T : Bool → Site} {T' : Bool → Site} {T'' : Bool → Site}

structure Arrow (A : Seal S T) (B : Seal S' T') extends Pocket.Arrow A.toPocket B.toPocket where
  D (v : Bool) : A.D v →+ B.D v
  inc (v : Bool) (x : A.D v) : (L v).onGlobal (A.inc v x) = B.inc v (D v x)

abbrev diagram (A : Seal S T) : Cospan where
  toBank := A.bank
  D v := single 0 (A.D v)
  inc v := AbSh.coaugFrom (A.inc v)

namespace Arrow

variable {A : Seal S T} {B : Seal S' T'} {C : Seal S'' T''}

lemma ext {f g : A.Arrow B} (h : f.toArrow = g.toArrow)
    (k : ∀ v, f.D v = g.D v) : f = g := by
  have k := funext k; cases f; cases g; cases h; cases k; rfl

@[simps toArrow D]
def id (A : Seal S T) : A.Arrow A where
  toArrow := .id _
  D _ := .id _
  inc _ _ := rfl

@[simps toArrow D]
def comp (g : B.Arrow C) (f : A.Arrow B) : A.Arrow C where
  toArrow := g.toArrow.comp f.toArrow
  D v := (g.D v).comp (f.D v)
  inc v x := by
    rw [Pocket.Arrow.comp_L, AbSh.Arrow.comp_onGlobal, AddMonoidHom.comp_apply, f.inc, g.inc]
    rfl

def diagram (f : A.Arrow B) : A.diagram.Hom B.diagram where
  toHom := f.bank
  D v := single.map 0 (f.D v)
  inc v := (AbSh.coaugFrom_natural _ (f.inc v)).symm

@[simp] lemma id_diagram : (id A).diagram = .id _ :=
  Cospan.Hom.ext Pocket.Arrow.id_bank fun _ => rfl

@[simp] lemma comp_diagram (g : B.Arrow C) (f : A.Arrow B) :
    (g.comp f).diagram = g.diagram.comp f.diagram :=
  Cospan.Hom.ext (Pocket.Arrow.comp_bank _ _) fun _ => rfl

end Arrow
end Seal
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
