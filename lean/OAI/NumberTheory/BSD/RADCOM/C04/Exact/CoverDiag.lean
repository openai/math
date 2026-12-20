module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Cover
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Map

/-! # Diagonal cover of diagrams -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Diag
open Sheet

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable {L : Ultra U W V}

variable [∀ i, (W i).Strict] [V.Strict]
variable {Z : Coh} [Z.Strict] {F : ∀ i, Z.Strong (W i)}
variable (D : L.Diag F)

def bind {A} (h : Z.Bundle A) :
    L.BBind (fun i => (F i).c.ob A) (D.c.ob A) :=
  .ofLink (D.blink h) rfl rfl (funext fun i => ((F i).eta_ob A).symm)

@[simp] theorem link_bind {A} (h : Z.Bundle A) : (D.bind h).link = D.blink h := by
  simp only [bind, BBind.link_ofLink]

variable {N : Net} {X : Z.C.Table N}

def cover (hx : X.Valid) (h : ∀ j, Z.Bundle (X.obj j)) :
    L.Cover (fun i => (F i).c.table X) (D.c.table X) where
  bind j := D.bind (h j)
  edge e := by
    change (D.bind (h (N.src e))).link.Arr (D.bind (h (N.tgt e))).link _ _
    simp only [link_bind]
    exact D.blink_arr _ _ (hx e)

@[simp] theorem pt_cover (hx : X.Valid) (h : ∀ j, Z.Bundle (X.obj j)) (j) :
    (D.cover hx h).pt j = D.blink (h j) :=
  D.link_bind _

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.Diag
