module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Cospan

/-! Composition of cochain diagram morphisms. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

namespace Bank.Hom

variable {A : Bank} {B : Bank} {D : Bank} {E : Bank}

lemma ext {f g : A.Hom B} (h : f.U = g.U) (k : ∀ v, f.L v = g.L v) : f = g := by
  have k := funext k; cases f; cases g; cases h; cases k; rfl

@[simps U L]
def id (A : Bank) : A.Hom A where
  U := .id _
  L _ := .id _
  res _ := rfl

@[simps U L]
def comp (g : B.Hom D) (f : A.Hom B) : A.Hom D where
  U := g.U.comp f.U
  L v := (g.L v).comp (f.L v)
  res v := by rw [← Cx.Hom.comp_assoc, g.res, Cx.Hom.comp_assoc, f.res, ← Cx.Hom.comp_assoc]

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

lemma comp_assoc (h : D.Hom E) (g : B.Hom D) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma id_C : (id A).C = .id _ := rfl

@[simp] lemma comp_C (g : B.Hom D) (f : A.Hom B) : (g.comp f).C = g.C.comp f.C := rfl

end Bank.Hom

namespace Cospan.Hom

variable {A : Cospan} {B : Cospan} {C : Cospan} {E : Cospan}

lemma ext {f g : A.Hom B} (h : f.toHom = g.toHom) (k : ∀ v, f.D v = g.D v) : f = g := by
  have k := funext k; cases f; cases g; cases h; cases k; rfl

@[simps toHom D]
def id (A : Cospan) : A.Hom A where
  toHom := .id _
  D _ := .id _
  inc _ := rfl

@[simps toHom D]
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  toHom := g.toHom.comp f.toHom
  D v := (g.D v).comp (f.D v)
  inc v := by rw [← Cx.Hom.comp_assoc, g.inc, Cx.Hom.comp_assoc, f.inc, ← Cx.Hom.comp_assoc]; rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

lemma comp_assoc (h : C.Hom E) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma id_tot : (id A).tot = .id _ := rfl

@[simp] lemma comp_tot (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).tot = g.tot.comp f.tot := rfl

lemma insert_natural (f : A.Hom B) :
    f.expanded.comp A.insert = B.insert.comp f.toHom := by
  refine Bank.Hom.ext ?_ fun _ => rfl
  ext i x
  exact prod.ext rfl (map_zero (f.allD.f _))

lemma toTot_natural (f : A.Hom B) :
    f.tot.comp A.toTot = B.toTot.comp f.C :=
  congrArg Bank.Hom.C f.insert_natural

end Cospan.Hom

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel
