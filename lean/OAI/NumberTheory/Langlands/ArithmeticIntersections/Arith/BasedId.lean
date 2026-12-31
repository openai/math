module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id

/-! Identity based map. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R : Arith}

@[instance_reducible]
protected def BasedAddMap.id (F : AF C R.B) : BasedAddMap F F where
  toAddMap := (Map.id R).toAddMap
  iso := {
    app X := isoObj (.refl (R.obj (F X)))
    natural f := by
      change R.obj.map (F.map f) ≫ₐ aid _ = aid _ ≫ₐ R.obj.map (F.map f)
      simp
  }

variable [Tensor C]

@[instance_reducible]
protected def BasedMap.id (F : TFun C R.B) : BasedMap F F where
  toMap := Map.id R
  iso := (BasedAddMap.id F.toAF).iso
  iso_mul X Y := by
    let f := R.obj.map (F.mul X Y).hom
    change (aid _ ≫ₐ f) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ f
    simp
  iso_unit := by
    let f := R.obj.map F.unit.hom
    change (aid _ ≫ₐ f) ≫ₐ aid _ = f
    simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
