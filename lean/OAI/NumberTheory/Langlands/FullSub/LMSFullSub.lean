module

public import OAI.NumberTheory.Langlands.RowFun.RowFun
public import OAI.NumberTheory.Langlands.LMSRegular
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Rows on a full subcategory

The inclusion of a full tensor subcategory as row functor.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FullSub

variable {C D : Ac} [Tensor C] [Tensor D] [Rows C] [Rows D]
  (P : FullSub C) [P.MulClosed] [P.UnitClosed]

instance : Rows P.cat where
  Grade := Rows.Grade C
  Active g X := Rows.Active g (P.incl X)
  active_one := Rows.active_one
  active_mul := Rows.active_mul
  active_sum := Rows.active_sum
  dim g X := Rows.dim g (P.incl X)
  dim_pos := Rows.dim_pos
  dim_one := Rows.dim_one
  dim_mul := Rows.dim_mul
  dim_sum := Rows.dim_sum
  dim_iso h k e := Rows.dim_iso h k (P.incl.iso e)

instance [Rows.Regular C] : Rows.Regular P.cat where
  subsingleton := inferInstanceAs (Subsingleton (Rows.Grade C))
  active h := Rows.Regular.active (C := C) h

@[instance_reducible] def inclR : RowFun P.cat C where
  toTFun := P.inclT
  grade := MonoidHom.id _
  active A := A.active
  dim _ := rfl

@[instance_reducible] def liftR (F : RowFun D C) (h : ∀ X, P.mem (F X)) :
    RowFun D P.cat where
  toTFun := P.liftT F h
  grade := F.grade
  active := F.active
  dim := F.dim

@[instance_reducible] def liftRow (A : Row C) (h : P.mem A.obj) : Row P.cat :=
  ⟨⟨A.obj, h⟩, A.grade, A.active⟩

def liftRowIso {A B : Row P.cat} (e : (P.inclR.row A).Iso (P.inclR.row B)) :
    A.Iso B :=
  ⟨P.liftIso e.toIsoA, e.same⟩

@[simp] theorem inclR_liftRow (A : Row C) (h : P.mem A.obj) :
    P.inclR.row (P.liftRow A h) = A := rfl

theorem inclR_sumIso {A B : Row P.cat} (h : A.Same B) :
    P.inclR.sumIso h = Row.Iso.refl _ := by
  apply Row.Iso.ext
  change (P.incl.bipIso A.obj B.obj).inv = aid _
  change bip.desc bip.inl bip.inr = aid _
  simp

theorem inclR_mulIso (A B : Row P.cat) : P.inclR.mulIso A B = Row.Iso.refl _ := rfl
theorem inclR_unitIso : P.inclR.unitIso = Row.Iso.refl _ := rfl

end OAI.NumberTheory.Langlands.FullSub
