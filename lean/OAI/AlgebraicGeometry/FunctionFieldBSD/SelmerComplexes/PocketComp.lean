module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Pocket
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.CospanComp

/-! Composition of pocket morphisms. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

variable {S : Site} {T : Bool → Site} {S' : Site} {T' : Bool → Site}
variable {S'' : Site} {T'' : Bool → Site} {S''' : Site} {T''' : Bool → Site}

namespace Arrow
variable {A : Pocket S T} {B : Pocket S' T'} {D : Pocket S'' T''}
variable {E : Pocket S''' T'''}

lemma ext {f g : A.Arrow B} (h : f.U = g.U) (k : ∀ v, f.L v = g.L v) : f = g := by
  have k := funext k; cases f; cases g; cases h; cases k; rfl

@[simps U L]
def id (A : Pocket S T) : A.Arrow A where
  U := .id _
  L _ := .id _
  res _ := by simp

@[simps U L]
def comp (g : B.Arrow D) (f : A.Arrow B) : A.Arrow D where
  U := g.U.comp f.U
  L v := (g.L v).comp (f.L v)
  res v := by rw [← AbSh.Arrow.comp_assoc, g.res, AbSh.Arrow.comp_assoc, f.res,
    ← AbSh.Arrow.comp_assoc]

@[simp] lemma id_comp (f : A.Arrow B) : (id B).comp f = f := by
  apply ext <;> simp
@[simp] lemma comp_id (f : A.Arrow B) : f.comp (id A) = f := by
  apply ext <;> simp

lemma comp_assoc (h : D.Arrow E) (g : B.Arrow D) (f : A.Arrow B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  apply ext <;> simp [AbSh.Arrow.comp_assoc]

@[simp] lemma id_bank : (id A).bank = .id _ := by
  apply Bank.Hom.ext <;> simp [bank, Pocket.bank]

@[simp] lemma comp_bank (g : B.Arrow D) (f : A.Arrow B) :
    (g.comp f).bank = g.bank.comp f.bank := by
  apply Bank.Hom.ext <;> simp [bank, AbSh.Arrow.single_comp, CxSh.Arrow.rg_comp]

@[simp] lemma id_C : (id A).C = .id _ := by simp [C]

@[simp] lemma comp_C (g : B.Arrow D) (f : A.Arrow B) :
    (g.comp f).C = g.C.comp f.C := by simp [C]

end Arrow

namespace Hom
variable {A : Pocket S T} {B : Pocket S T} {D : Pocket S T}
variable {E : Pocket S T}

lemma ext {f g : A.Hom B} (h : f.U = g.U) (k : ∀ v, f.L v = g.L v) : f = g := by
  have k := funext k; cases f; cases g; cases h; cases k; rfl

@[simps U L]
def id (A : Pocket S T) : A.Hom A where
  U := .id _
  L _ := .id _
  res v := (Arrow.id A).res v

@[simps U L]
def comp (g : B.Hom D) (f : A.Hom B) : A.Hom D where
  U := g.U.comp f.U
  L v := (g.L v).comp (f.L v)
  res v := by
    rw [AbSh.Hom.comp_arrow, AbSh.Hom.comp_arrow]
    exact (g.arrow.comp f.arrow).res v

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma comp_arrow (g : B.Hom D) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (AbSh.Hom.comp_arrow _ _) (fun _ => AbSh.Hom.comp_arrow _ _)

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

lemma comp_assoc (h : D.Hom E) (g : B.Hom D) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma id_bank : (id A).bank = .id _ := Arrow.id_bank

@[simp] lemma comp_bank (g : B.Hom D) (f : A.Hom B) :
    (g.comp f).bank = g.bank.comp f.bank := by simp [bank]

@[simp] lemma id_C : (id A).C = .id _ := by simp [C]

@[simp] lemma comp_C (g : B.Hom D) (f : A.Hom B) :
    (g.comp f).C = g.C.comp f.C := by simp [C]

lemma arrow_bank (f : A.Hom B) : f.arrow.bank = f.bank := rfl
lemma arrow_C (f : A.Hom B) : f.arrow.C = f.C := rfl

end Hom
end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket
